From Candidate Require Import ProofBatch0080 ProofBatch0123 ProofBatch0092 ProofBatch0081 ProofBatch0084 ProofBatch0094 ProofBatch0108 ProofBatch0107 ProofBatch0109 ProofBatch0090 ProofBatch0009 ProofBatch0035 ProofBatch0066 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0027 ProofBatch0001 ProofBatch0057 ProofBatch0003 ProofBatch0000 ProofBatch0022 ProofBatch0023 ProofBatch0083 ProofBatch0042 ProofBatch0014 ProofBatch0120 ProofBatch0075 ProofBatch0015 ProofBatch0013 ProofBatch0097 ProofBatch0063 ProofBatch0043 ProofBatch0034 ProofBatch0077 ProofBatch0082 ProofBatch0067 ProofBatch0036 ProofBatch0018 ProofBatch0054 ProofBatch0005 ProofBatch0079 ProofBatch0056 ProofBatch0006 ProofBatch0078 ProofBatch0045 ProofBatch0074 ProofBatch0007 ProofBatch0046 ProofBatch0026 ProofBatch0059 ProofBatch0058 ProofBatch0073 ProofBatch0088 ProofBatch0100 ProofBatch0037 ProofBatch0038 ProofBatch0012 ProofBatch0030 ProofBatch0044 ProofBatch0053 ProofBatch0049 ProofBatch0047 ProofBatch0055 ProofBatch0028 ProofBatch0039 ProofBatch0061 ProofBatch0062 ProofBatch0051 ProofBatch0041 ProofBatch0076 ProofBatch0069 ProofBatch0070 ProofBatch0068 ProofBatch0024 ProofBatch0072 ProofBatch0060 ProofBatch0052 ProofBatch0117 ProofBatch0095 ProofBatch0101 ProofBatch0099 ProofBatch0033 ProofBatch0089 ProofBatch0118 ProofBatch0071 ProofBatch0096 ProofBatch0091 ProofBatch0011 ProofBatch0020 ProofBatch0103 ProofBatch0106 ProofBatch0110 ProofBatch0122 ProofBatch0105 ProofBatch0085 ProofBatch0121 ProofBatch0098 ProofBatch0086 ProofBatch0114 ProofBatch0064 ProofBatch0102 ProofBatch0093.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qaa5.
Import Qnb QaIw.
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

Lemma YkyL(y:T)frames:
packet_order y frames ->packets_ordered y frames.
Proof.
induction frames as[|[ev rec]tail IH];[exact(fun h=>h)|].
intros(_ & Old & High);exact(conj(IH Old)High).
Qed.

Definition YbNs(x y:T)bs tx msg fence first parent prev(rest:list(word 64*word 64)):=
Ycp y parent prev /\
(forall p r,List.In(p,r)rest ->YaJb x y p) /\

YeG x y bs tx msg fence first /\
(forall hp,Yo x hp ->pop_origin x y parent hp) /\
Ya8I x y bs tx msg fence first parent.

Lemma YgOG input ctxt s0 k cut head bs tx msg fence first(x y:T)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->YbL start x ->YbM(dec_clock x)y j ->
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
(forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
Yj y msg 32=Yj x msg 32 /\YbNs x y bs tx msg fence first parent prev rest) ->
Yj y msg 32=Yj x msg 32 /\Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order Effect.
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
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(Target & Parent & Keep & Pass & Origin & New).
split;[exact Target|].
pose proof Own as(_ & (hp & _ & _ & _ & Hp & _) & _).
specialize(Origin hp Hp).
destruct(proj2 Full _ _ _ C)as((old & _ & Packet & _) & (l & Place & Slot) & _).
assert(Placed:YBC y parent prev l /\Yj y parent 88=panSem.Word l).
{ split.
- intros base cap B Size.
apply(Place base cap).
+ rewrite <-B;unfold Yj;symmetry;apply W;right;exists 8;split;[now left|reflexivity].
+ rewrite <-Size;unfold Yj;symmetry;apply W;right;exists 232;split;[cbn;auto 6|reflexivity].
- destruct Origin as(_ & v & Open & Close & _);rewrite Slot in Open;injection Open as <-;exact Close. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Ct:YaK y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl & T0);injection T0 as <- <- <-.
exact(Yo4 x y parent prev _ _ More(proj1(Ypi _ _ _ _ _ Sub))Obs). }
pose proof Own as(owns & R & _).
destruct(Pass owns R)as(_ & (stop & _ & _ & _ & Stop & _) & _).
destruct(Order child rec _ C)as(_ & (Big & _) & _).
pose proof(YkJQ x y parent prev bs tx msg fence first hp stop
(proj1(proj2 Packet)parent prev(or_introl eq_refl))Parent Stop Big Origin Pass New)as Move.
pose proof(Ykbv x y child rec parent prev rest root _ bs tx msg fence first hp stop
C N Packet Floor Own Order Hp Stop St Obs Origin Move)as Post.
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M
(Yn _ _ _ _ _ _ H(Ycf head x Pre))).
assert(Tail:YxP y rest).
{ refine(YccC x y root stack0 parent prev rest hp Sub
(fun p r I=>proj1(proj2 Packet)p r(or_intror I))Hp
(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YWE YU(dec_clock x)y low _(proj1 Mx)_ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros q Hi;apply Obs;split;[now right|];intro Eq;subst q.
rewrite Yq in Hi by(pose proof(w2n_lt parent);lia);lia. }
pose proof(YkyL y _(proj2(proj2 Post)parent prev rest Ct))as Ord.
pose proof(YdIZ y parent prev rest Ord Parent Tail)as Sep.
split;[|exact Post].
exact(YgU3 start x y(cut+1)child rec parent prev rest M(Yad _ _ _ D)
U P ltac:(lia)ltac:(lia)Full C Obs St R9(conj Parent(conj Tail Sep)) (ex_intro _ l Placed)).
Qed.
End Qaa5.

Module QdF7.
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
Import Qkh QbuI QGm Qcbt Qbpz QU Qm5 Qap Qf7 Qcc Qm4 QQd QQ QqV Qmz QcLw QGU QjA QN Qaq Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YkbI(s u z:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
YaK s child top((parent,prev)::rest) ->
YrE s msg ->Yrv s bs tx msg fence first ->YtQ s ->
YG parent ->w2n child+280<=w2n parent ->
Ycp u parent prev ->mapped u ->Ya u(strlit "child")child ->
Yd0 u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yc0,u)=(None,z) ->
YadR s u parent ->
YeG s u bs tx msg fence first ->
Ycp z parent prev /\
(forall p r,List.In(p,r)rest ->forall b len,Yef s p b len ->
forall q,YA b len q ->memory z q=memory u q).
Proof.
intros C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass.
destruct(YeR1 s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain & Logs).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
split;[exact(Yc6n u z parent prev h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|].
change(w2n h<=scratchStart)in Limit.
destruct(Yad8 u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)Logs)
as(Log & Base).
destruct(Order child top _ C)as(_ & (_ & _ & Earlier) & _).
destruct(Own)as(owns & R & Seg).
destruct(Pass owns R)as(more & Ru & Sub).
destruct Ru as(h' & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
intros p r Old b len Part q Cell.
refine(Yaxx u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]
Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run q(or_intror _)).
pose proof(Seg child top _ C p r(or_intror(or_intror Old))b len(or_introl Part))as A.
destruct(Fit b len(Sub b len A))as(_ & _ & Roof).
unfold YA in Cell;split;[lia|].
intros a size Item;left.
pose proof(proj1(YaQj s u parent Prefix)a size Item)as Back.
pose proof(Earlier a size Back p r Old b len(or_introl Part));lia.
Qed.
End QdF7.

Module QafS.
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
Import Qkh Qb9 QU Qm5 Qap Qf7 Qcc Qm4 QQd QQ QqM QqV Qmz QcLw Qaa5 QdF7 QbuI QGU QaS QjA QN Qaq QaxV Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition YQR {F}(s u z:state 64 F)parent(rest:list(word 64*word 64)):=
memaddrs z=memaddrs u /\
(forall low,YaG low(globals u) ->YaG low(globals z)) /\
(forall p,YdW u parent p ->memory z p=memory u p) /\
(forall p r,List.In(p,r)rest ->forall b len,Yef s p b len ->
forall q,YA b len q ->memory z q=memory u q).

Definition YaQk {F}(s t:state 64 F)child parent prev rest bs tx msg fence first:=
(YQR s s t parent rest /\YeG s t bs tx msg fence first) \/
exists u z pl rows n bo arr log builder,
mapped u /\Ya u(strlit "child")child /\
Yd0 u parent prev bs pl rows n bo arr tx log builder msg fence first /\
evaluate(Yc0,u)=(None,z) /\
YQR s s u parent rest /\YQR s z t parent rest /\
YeG s u bs tx msg fence first /\Yb1 z t bs tx msg fence first.

Lemma YgEn(s u z:T)parent rest:
YQR s u z parent rest ->
forall h k,Yo u h ->w2n h<=w2n Yy ->Yo z k ->w2n h<=w2n k.
Proof.
intros(_ & Grow & _)h k H Lim K.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Lim))))as(t & P & L & _).
unfold Yo in K;rewrite K in P;injection P as <-;exact L.
Qed.

Lemma YcvZ(s t:T)parent prev rest bs tx msg fence first:
YG parent ->Ycp s parent prev ->
YQR s s t parent rest ->YeG s t bs tx msg fence first ->
YbNs s t bs tx msg fence first parent prev rest.
Proof.
intros Fr Before(D & Grow & Words & Park)Pass.
pose proof(Ya6X s t parent prev Before Words)as Band.
pose proof(YmX s t parent prev Before D Grow Words)as After.
refine(conj After(conj(fun p r I b len=>Park p r I b len)(conj Pass(conj _ _)))).
- intros hp _;exact(proj1(YgEi s t parent prev hp bs tx msg fence first Fr After Band)).
- exact(proj2(YgEi s t parent prev(n2w 0)bs tx msg fence first Fr After Band)).
Qed.

Lemma YcvY(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
YaK s child top((parent,prev)::rest) ->
YrE s msg ->Yrv s bs tx msg fence first ->YtQ s ->
YG parent ->w2n child+280<=w2n parent ->
Ycp s parent prev ->mapped u ->Ya u(strlit "child")child ->
Yd0 u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yc0,u)=(None,z) ->
YQR s s u parent rest ->YQR s z t parent rest ->
YeG s u bs tx msg fence first ->Yb1 z t bs tx msg fence first ->
YbNs s t bs tx msg fence first parent prev rest.
Proof.
intros C Floor Own Order Fr Gap Before M Ch I Run First Last Pass End.
pose proof First as(D & G & Keep & Park).
pose proof Last as(D' & G' & Keep' & Park').
pose proof(Ya6X s u parent prev Before Keep)as Prefix.
pose proof(YmX s u parent prev Before D G Keep)as Full.
destruct(YkbI s u z child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Order Fr Gap Full M Ch I Run Prefix Pass)as(Merged & Protected).
pose proof(Ya6X z t parent prev Merged Keep')as Suffix.
pose proof(YmX z t parent prev Merged D' G' Keep')as After.
assert(Low:forall hp h,Yo s hp ->Yo u h ->w2n hp<=w2n h).
{ destruct Own as(_ & (hp & _ & _ & _ & Ptr & _ & Limit & _) & _).
intros x h H K;unfold Yo in H;rewrite Ptr in H;injection H as <-.
exact(YgEn s s u parent rest First hp h Ptr Limit K). }
assert(Grow:forall h stop,Yo z h ->Yo t stop ->w2n h<=w2n stop).
{ destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _).
destruct(YabK u z hp M Ptr Al Limit Run)as(h & P & _ & _ & Hi).
intros k stop H T0;unfold Yo in H;rewrite P in H;injection H as <-.
exact(YgEn s z t parent rest Last h stop P Hi T0). }
destruct(Ykbr s u z t child top parent prev rest bs pl rows n bo arr tx log builder msg fence first
C Floor Own Fr Gap Full After M Ch I Run Prefix Suffix Low Grow Pass End)as(Move & _ & Origin & Add).
refine(conj After(conj _(conj Move(conj Origin Add)))).
intros p r Old b len Part q Cell.
now rewrite(Park' p r Old b len Part q Cell),(Protected p r Old b len Part q Cell),(Park p r Old b len Part q Cell).
Qed.
End QafS.

Module QalH.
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
Import QDE Qkh QalQ Qb9 Qpa Qa1b QY QZ Qap Qf7 Qcc Qxg Qjz Q07 Qmz QafS QGU QeX QjA QN Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YgEo(s u z:T)parent prev rest:
Ycp s parent prev ->YQR s s u parent rest ->
(forall p r,List.In(p,r)rest ->forall b len,Yef s p b len ->Yef u p b len) ->
YQR u u z parent rest ->YQR s s z parent rest.
Proof.
intros P(D & Grow & Keep & Park)Lift(Dz & Gz & Kz & Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite <- (Keep q Q);apply Kz.
refine(Y30 u s parent prev q(YmX s u parent prev P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y30 s u parent prev b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len(Lift p r Old b len Part)q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition pop_transfer {F}(en mid:state 64 F)parent prev rest bs tx msg fence first:=
Ycp en parent prev /\YQR en en mid parent rest /\
YeG en mid bs tx msg fence first /\
forall p q,List.In(p,q)rest ->forall b len,Yef en p b len ->Yef mid p b len.

Lemma Yhjy(en mid t:T)child parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
YaQk mid t child parent prev rest bs tx msg fence first ->
YaQk en t child parent prev rest bs tx msg fence first.
Proof.
intros(F & First & Pass & Lift)[(Span & Rest)|(u & z & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & Span & (D & G & W & Park) & R & End)].
- left;exact(conj(YgEo en mid t parent prev rest F First Lift Span)
(YpL en mid t _ _ _ _ _ Pass Rest)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj(YgEo en mid u parent prev rest F First Lift Span)
(conj _(conj(YpL en mid u _ _ _ _ _ Pass R)End))))))).
exact(conj D(conj G(conj W(fun p q H b len L=>Park p q H b len(Lift p q H b len L))))).
Qed.

Lemma YgD3(s u:T)parent prev rest bs tx msg fence first:
YG parent ->scratchStart<=w2n prev ->
Ycp s parent prev ->YxP s rest ->
(forall p r,List.In(p,r)rest ->YG p) ->
YjD s u ->Yb1 s u bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YaJb s u p) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros Fr Low Full Older Frames(High & _ & D & Grow)Pass Park.
change(w2n Yy)with scratchStart in High.
assert(Span:YQR s s u parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Q;pose proof(Yev s parent prev Full)as Pair.
destruct(YaXP s parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YIC s parent prev hp q Pair Fr H Q Below)as(b & len & Part & Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Lift:forall p r,List.In(p,r)rest ->forall b len,Yef s p b len ->Yef u p b len).
{ intros p r I b len A.
destruct(Frames p r I)as(P & Roof & _).
destruct(Older p r I)as(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj u p 136=Yj s p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YAS u s p tab b len(eq_trans Slot Pub) (eq_sym Slot)_ A).
intros i[<-|[<-|[<-|[<-|[]]]]];symmetry;apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
assert(Pre:YeG s u bs tx msg fence first).
{ intros owns R;exists owns;exact(conj(Pass owns R)(fun b len A=>A)). }
exact(conj Full(conj Span(conj Pre Lift))).
Qed.

Lemma Ykbn(start s u:T)child rec parent prev rest bs tx msg fence first log:
YaK s child rec((parent,prev)::rest) ->
Yt4 start s ->Yrv s bs tx msg fence first ->
YG parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->YG p) ->
YjD s u ->Yb1 s u bs tx msg fence first ->
YHF s u log ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef s p b len ->
Ybtq s log b len) ->
pop_transfer s u parent prev rest bs tx msg fence first.
Proof.
intros C Head(owns & R & Seg)Fr Low Older Prot Pass Journal Clear.
destruct(proj2 Head _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
refine(YgD3 s u parent prev rest bs tx msg fence first Fr Low
(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older Prot Pass _).
intros p r Old b len Part.
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)))as(Base & Size & Roof).
assert(Bound:forall hp,Yo s hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yo in H;rewrite Ptr in H;injection H as <-;exact Roof. }
exact(proj2(Journal b len(fun _=>False)Base Size Bound(Clear p r Old b len Part))).
Qed.
End QalH.

Module Qbr7.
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

Import Qb9 QbM Qh8 Qah QeO Qel QfF QbF Qap QaE QQ Qcf Qac QaS Qni QmP QN QhH Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yb6y {F}(s t:state 64 F)ev rec:=
memaddrs t=memaddrs s /\
(forall low,YaG low(globals s) ->YaG low(globals t)) /\
(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
(forall a,Yen ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb1 s t bs tx msg fence first.

Lemma YhXd {F}(s t:state 64 F)ev rec:
mapped s ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 t ev rec ->
evaluate(Ywz,s)=(None,t) ->Yb6y s t ev rec.
Proof.
intros Ms Fr Lo Gap Stack Run.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).

destruct(Ynl en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_ & Keep).

destruct(YsT en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
refine(conj D(conj _(conj Words(conj Keep _)))).
- intros low(hp & Ptr & Bound);exists hp;split;[|exact Bound].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
rewrite Keys by(cbn;auto);exact Ptr.
- intros bs tx msg fence first owns Rt.
exact(Yiz s(set_locals(locals s)u)_ _ _ _ _ _ Rt D Byte Keys(fun a B=>Words a ltac:(lia))).
Qed.

Lemma YbMc {F}(x y:state 64 F)ev rec:
Yl y=Yl x ->Yb6y x y ev rec.
Proof.
intros Eq;refine(conj(f_equal(@memaddrs 64 F)Eq)(conj _(conj _(conj _ _)))).
- now rewrite(f_equal(@globals 64 F)Eq:globals y=globals x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- now rewrite(f_equal(@memory 64 F)Eq:memory y=memory x).
- intros;apply Ya1;exact Eq.
Qed.

Lemma YgD2 {F}(x y z:state 64 F)ev rec:
Yb6y x y ev rec ->Yb6y y z ev rec ->Yb6y x z ev rec.
Proof.
intros(D & G & W & H & R)(D' & G' & W' & H' & R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans(W' a B)(W a B))(conj(fun a B=>eq_trans(H' a B)(H a B))_)))).
intros bs tx msg fence first;apply(YeA x y z);auto.
Qed.

Lemma YcvW {F}(z y:state 64 F)ev rec:
mapped z ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 y ev rec ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
Yb6y z y ev rec.
Proof.
intros M Fr Low Gap St[Eq|(h & u & H & Run & Y)].
- exact(YbMc z y ev rec Eq).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya0 u ev rec)by(change(Ya0(Yl u)ev rec);now rewrite <-Y).
exact(YgD2 z h y ev rec(YbMc z h ev rec H)
(YgD2 h u y ev rec(YhXd h u ev rec Mh Fr Low Gap Su Run)
(YbMc u y ev rec Y))).
Qed.
End Qbr7.

Module QbdF.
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

Import Qb9 Q1l Qap Qbr7 QaS Qov QmP QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition pop_word(ev rec a:word 64):=
w2n a+8<=scratchStart \/
(w2n rec+104<=w2n a /\w2n a<w2n ev /\scratchStart<=w2n a) \/
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.

Definition pop_tail {F}(s t:state 64 F)ev rec:=
memaddrs t=memaddrs s /\
(forall low,YaG low(globals s) ->YaG low(globals t)) /\
(forall a,pop_word ev rec a ->memory t a=memory s a) /\
forall bs tx msg fence first,Yb1 s t bs tx msg fence first.

Lemma YboQ {F}(s t:state 64 F)ev rec:
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yb6y s t ev rec ->pop_tail s t ev rec.
Proof.
intros Fr Low Gap(D & G & Heap & Keep & R).
refine(conj D(conj G(conj _ R))).
intros a[B|H];[apply Heap;lia|exact(Keep a(proj1(proj2(Yae4 ev rec a Fr Low Gap H))))].
Qed.

Lemma YbMf {F}(x y z:state 64 F)ev rec:
pop_tail x y ev rec ->pop_tail y z ev rec ->pop_tail x z ev rec.
Proof.
intros(D & G & W & R)(D' & G' & W' & R').
refine(conj(eq_trans D' D)(conj(fun low A=>G' low(G low A))(conj
(fun a B=>eq_trans(W' a B)(W a B))_))).
intros bs tx msg fence first;apply(YeA x y z);auto.
Qed.

Lemma YcvX {F}(s t:state 64 F)ev rec:
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yxv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,pop_word ev rec a ->memory t a=memory s a) ->pop_tail s t ev rec.
Proof.
intros D B K W;refine(conj D(conj _(conj W _))).
- intros low(hp & Ptr & Bound);exists hp;split;[rewrite K by(now left);exact Ptr|exact Bound].
- intros bs tx msg fence first owns Rt.
exact(Yiz s t _ _ _ _ _ _ Rt D B K(fun a A=>W a(or_introl A))).
Qed.
End QbdF.

Module Qb4G.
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
Import Qb9 QL4 QY Qyl QT7 QBk QZ Qap QbfM QahF Qf7 QaE QQ QUq QsS QR5 QafS QbdF QaS QjA QN Qaq Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Definition YeRX {F}(s t:state 64 F)ev rec:=
memaddrs t=memaddrs s /\
(forall low,YaG low(globals s) ->YaG low(globals t)) /\
(forall a,pop_word ev rec a ->
(YaG(w2n a+8)(globals s) \/ scratchStart<=w2n a) ->
memory t a=memory s a) /\
forall bs tx msg fence first,Yb1 s t bs tx msg fence first.

Lemma Ycnb {F}(s t:state 64 F)ev rec:
pop_tail s t ev rec ->YeRX s t ev rec.
Proof. intros(D & G & W & P);exact(conj D(conj G(conj(fun a A _=>W a A)P))). Qed.




Lemma YbMd ev rec a i:
YG ev ->pop_word ev rec a ->i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w.
Proof.
intros(Lo & Hi & _)Q I A B E;subst a;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Q as[Small|[(_ & Small & _)|[Eq|Eq]]].
- rewrite Off in Small by lia;lia.
- rewrite Off in Small by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
Qed.

Lemma YdMz {F}(s t:state 64 F)ev rec r:
code s=Yi ->YD s ev ->YG ev ->
evaluate(Ynh,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros C Ev Fr Run;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YcvX s t ev rec D B(fun k _=>Y5v s t r k C Run)_).
intros a A;apply(YKC s t ev r C Ev Run).
intros i I;apply(YbMd ev rec a i Fr A);cbn in I;lia.
Qed.

Lemma YgEa {F}(s t:state 64 F)ev rec hp empty:
mapped s ->YG ev ->YD s ev ->
Yo s hp ->w2n hp<=scratchStart ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yj s ev 216=panSem.Word(n2w 0) ->
evaluate(Yn7,s)=(None,t) ->YeRX s t ev rec.
Proof.
intros M Fr Ev Ptr Hi Emp Zero Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Away:forall a,pop_word ev rec a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply(YbMd ev rec a j Fr A);cbn in J;lia. }
destruct(Yad9 s t M Run)as(len & N & Bound).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)N Ev Emp Run)as(Gl & Keep).
apply Ycnb;apply(YcvX s t ev rec D B);[intros;now rewrite Gl|intros a A;exact(Keep a(Away a A))].
- pose proof Fr as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n len).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n len)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n len),Z;reflexivity|lia]. }
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(YacS s t ev hp len(n2w 0)(proj1 M)Ev Ptr Hi Lo
ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit Run)
as(Keys & Span & _ & _ & _ & Keep).
change(w2n Yy)with scratchStart in Span.
assert(Stop:Yo t(Y7P hp len))by(unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity).
refine(conj D(conj _(conj _ _))).
+ intros l(h & Ph & Lim);unfold Yo in Ptr;rewrite Ptr in Ph;injection Ph as <-.
exists(Y7P hp len);split;[exact Stop|change(w2n Yy)with scratchStart;lia].
+ intros a A H;refine(Keep a _(Away a A)).
destruct H as[(h & Ph & Lim)|High];[left|right;lia].
unfold Yo in Ptr;rewrite Ptr in Ph;injection Ph as <-;lia.
+ intros bs tx msg fence first owns Rt.
refine(YEO s t _ _ _ _ _ hp _ owns Rt Ptr Stop _ _ _ _ D B _).
* unfold Y7P,Yaa;apply aligned_align.
* change(w2n Yy)with scratchStart;lia.
* now rewrite Keys,FLOOKUP_UPDATE.
* now rewrite Keys,FLOOKUP_UPDATE.
* intros a A;apply Keep;[now left|apply Away;left;lia].
Qed.

Lemma YcvT {F}(x s t:state 64 F)parent prev rest hp:
YG parent ->Ycp s parent prev ->Yo s hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,Yef x p b len ->
forall a,YA b len a ->YaG(w2n a+8)(globals s)) ->
YeRX s t parent prev ->YQR x s t parent rest.
Proof.
intros Fr Full Ptr Limit Older(D & Grow & Keep & _).
refine(conj D(conj Grow(conj _ _))).
- intros a A.
destruct(YxU s parent prev hp a(Yev s parent prev Full)Fr Ptr A)as[H|H].
+ apply Keep;[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
+ refine(Keep a(or_intror H)(or_intror _)).
pose proof Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
destruct H as[(_ & _ & S)|[->| ->]];[exact S| |];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros p r Old b len Part a Cell.
pose proof(Older p r Old b len Part a Cell)as Fit.
apply Keep;[left|now left].
destruct Fit as(h & _ & L & B);change(w2n h<=scratchStart)in B;lia.
Qed.
End Qb4G.

Module QcLx.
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
Import Qnr QDE Qd6 Qb9 QbKx QaTh QY Qap Qf7 Qa0 QQ QdS QqM Qt3 QaH Q07 Q06 Qcf QJ Qb4G QafS QxF QjA QiU Qjt QmP QN Qaq Qay Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Lemma YkbC(s t:S)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
Yh3 s ev ->YER s ev rec ->Ycp s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
globals t=globals s /\
(forall a,YdW s ev a ->memory t a=memory s a) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Proof.
intros M Fr St Fit(l & Slot & Place)Full Run Flow.
destruct(YcOz s t args ev rec r M Fr St Fit Run Flow)as(-> & G & _).
split;[exact G|].
destruct St as(Ev & Cur & Empty & base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Rest).
unfold Yh3,Ybh in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YaQ YI(discard "stack_push" args)s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & j & A & L & Body & _ & -> & _).
assert(Enter:QJ.entry_call s(strlit "stack_push")args body ls sh)
by(exists vs;exact(conj A(conj L(Yaw0 _ _ _ _ _ Run)))).
destruct(YB4 s args body ls sh(proj1 M)Enter)as(-> & Width).
pose proof(YWG(set_locals ls(dec_clock s))z ev base cap sp rv M Fr Ev B Sp Cap
(proj1 Fit)(proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Body)as Keep.
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
pose proof(Yev s ev rec Full)as Pair.
split.
- intros a Own;apply Keep.
+ assert(Apart:(forall q,Yj s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as <-;exact Bound. }
destruct(YP4 s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold Ylg;lia.
+ destruct(Ydgu s ev rec hp a Pair Fr H Own)as[Below|(_ & Away)];[|apply Away;cbn;auto].
apply(YbMd ev rec a 16 Fr(or_introl Below));lia.
- intros a A0;apply Keep;[unfold Ylg;lia|apply(YbMd ev rec a 16 Fr(or_introl A0));lia].
Qed.

Lemma YgEe(x s u t:S)args ev rec rest r:
mapped u ->YG ev ->Ya0 u ev rec ->
Yh3 u ev ->YER u ev rec ->Ycp s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,Yef x p b len ->w2n b+len<=scratchStart) ->
YQR x s u ev rest ->
evaluate(discard "stack_push" args,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory u a) /\
YQR x s t ev rest /\forall bs tx msg fence first,Yb1 u t bs tx msg fence first.
Proof.
intros M Fr St Fit Log P Old(D & Grow & W & Park)Run Flow.
pose proof(YmX s u ev rec P D Grow W)as Pu.
destruct(YkbC u t args ev rec r M Fr St Fit Log Pu Run Flow)as(G & Words & Heap).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
split;[exact Heap|].
split.
- refine(conj(eq_trans Dt D)(conj _(conj _ _))).
+ now rewrite G.
+ intros q Q;refine(eq_trans(Words q _)(W q Q)).
refine(Y30 u s ev rec q Pu _ Q).
intros b B;symmetry;exact(W b(Y30 s u ev rec b P W B)).
+ intros p q I b len L a A;rewrite Heap;[exact(Park p q I b len L a A)|].
specialize(Old p q I b len L);unfold YA in A;lia.
- intros bs tx msg fence first owns Rt.
refine(Yiz u t _ _ _ _ _ _ Rt Dt Bt _ Heap);now rewrite G.
Qed.
End QcLx.

Module Qcci.
Import Qae.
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
Import Qb9 QaTh Qa5L QY Qyl QBk QuS Qap Qf7 Qqo Qa0 Qqc QQ QYE QwA Qqk QwM Qcf Qb4G QcLx QafS QaS QxF QjA QN Qaq Qbh Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Definition Yb6z(x s:S) (rest:list(word 64*word 64)):=
forall p r,List.In(p,r)rest ->forall b len,Yef x p b len ->
forall a,YA b len a ->YaG(w2n a+8)(globals s).

Theorem Ybv6(x s t:S)p ev rec rest r hp:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
Yo s hp ->w2n hp<=scratchStart ->Yj s ev 216=panSem.Word(n2w 0) ->
Yh3 s ev ->YER s ev rec ->Ycp s ev rec ->
Yb6z x s rest ->
(forall p0 q,List.In(p0,q)rest ->forall b len,Yef x p0 b len ->w2n b+len<=scratchStart) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YQR x s t ev rest /\forall bs tx msg fence first,Yb1 s t bs tx msg fence first.
Proof.
intros Which M Fr Low Gap St Ptr Hi Zero Fit Log Full Old Bound Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Which as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r
ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto)
(proj1 M)Run Flow)as(u & Data & Push).
pose proof St as(Ev & Cur & (empty & Emp) & Pl).
pose proof(YgEa s u ev rec hp empty M Fr Ev Ptr Hi Emp Zero Data)as Alloc.
pose proof(YcvT x s u ev rec rest hp Fr Full Ptr Hi Old Alloc)as Span.
pose proof(YdSF s u ev rec hp empty M Ev Fr(or_introl Zero)Ptr Hi Low Gap Emp Data)as W.
pose proof(pre_keys Yn7 s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
pose proof(YcVq s u ev rec St W K)as Su.
assert(Fu:Yh3 u ev).
{ unfold Yh3,Ybh,Yj in *;rewrite !W by(unfold hcell,Y9Y;tauto);exact Fit. }
assert(Lu:YER u ev rec).
{ refine(YarV s u ev rec _ Log);intros i[->|[->| ->]];unfold Yj.
- apply W;unfold hcell,Y9Y;tauto.
- apply(proj1(proj2(proj2 Alloc)));[right;right;now left|right].
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia.
- apply W;unfold hcell,Y9Y;tauto. }
assert(Args:exists args,Yyo p=discard "stack_push" args).
{ destruct Which as[->| ->];[exists[YWd 0]|exists[YWd 1]];reflexivity. }
destruct Args as(args & Eq);rewrite Eq in Push.
destruct(YgEe x s u t args ev rec rest r(YP _ _ _ _ Data M)
Fr Su Fu Lu Full Bound Span Push Flow)as(Heap & End & Pass).
split.
- intros a A;rewrite Heap by lia;apply(proj1(proj2(proj2 Alloc)));[left;lia|left].
exists hp;split;[exact Ptr|change(w2n Yy)with scratchStart;lia].
- split;[exact End|intros bs tx msg fence first;apply(YeA s u t);[exact(proj2(proj2(proj2 Alloc))_ _ _ _ _)|apply Pass]].

Qed.
End Qcci.

Module Qbp3.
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

Import Parameters.
Import SourceSemantics.
Import Qkh QaTh Qa5L QY Qyl QBk Qap Qf7 QQ Qqk QwM Q07 Qcf Qb4G Qcci QafS QxF QjA QN Qaq Qbh Q8r Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

 
Lemma Yfqj(x s u v:S)ev rec rest:
Ycp s ev rec ->YQR x s u ev rest ->YQR x u v ev rest ->
YQR x s v ev rest.
Proof.
intros P(D & Grow & Keep & Park) (Dz & Gz & Kz & Z).
refine(conj(eq_trans Dz D)(conj(fun low A=>Gz low(Grow low A))(conj _ _))).
- intros q Q;rewrite <- (Keep q Q);apply Kz.
refine(Y30 u s ev rec q(YmX s u ev rec P D Grow Keep)_ Q).
intros b B;symmetry;exact(Keep b(Y30 s u ev rec b P Keep B)).
- intros p r Old b len Part q Cell.
rewrite(Z p r Old b len Part q Cell);exact(Park p r Old b len Part q Cell).
Qed.

Definition YYm(s:S)ev rec:=
Ya0 s ev rec /\Yh3 s ev /\YER s ev rec /\
Yj s ev 216=panSem.Word(n2w 0).

Lemma Ybv7(s t:S)ev rec:
YYm s ev rec ->YV7 s t ->parent_fields s t ev ->
Yj t ev 88=Yj s ev 88 ->YYm t ev rec.
Proof.
intros(St & Fit & Log & Zero)Keys F L.
assert(K:forall i,i=8 \/i=16 \/i=88 \/i=216 \/i=232 ->Yj t ev i=Yj s ev i).
{ intros i I;destruct(N.eq_dec i 88)as[->|N88];[exact L|apply F;unfold Yzi;cbn;lia]. }
refine(conj(YcVq s t ev rec St(YbBl _ _ _ F)Keys)(conj _(conj _ _))).
- unfold Yh3,Ybh in *;rewrite !K by tauto;exact Fit.
- refine(YarV s t ev rec _ Log);intros;apply K;tauto.
- rewrite K by tauto;exact Zero.
Qed.

Theorem Ykbk(s t:S)child ev rec rest r hp bs tx msg fence first:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yo s hp ->w2n hp<=scratchStart ->YYm s ev rec ->Ycp s ev rec ->
(forall p q,List.In(p,q)rest ->forall b len,Yef s p b len ->w2n b+len<=w2n hp) ->
w2n msg+176<=w2n hp ->
(forall a,evaluate(Yht,s)=(None,a) ->
Yj a msg 32=Yj s msg 32 /\
(forall p,scratchStart<=w2n p ->memory a p=memory s p) /\
YQR s s a ev rest /\YeG s a bs tx msg fence first) ->
evaluate(Yji,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t msg 32=Yj s msg 32 /\YaQk s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Older MsgEnd Rollback Run Flow.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
destruct(Rollback a Roll)as(Target & High & Span & Pass).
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
assert(Old:forall u:S,Yo u hp ->Yb6z s u rest).
{ intros u U p q I d len L w Cell;exists hp;split;[exact U|].
specialize(Older p q I d len L);unfold YA in Cell;change(w2n Yy)with scratchStart;lia. }
pose proof Span as(D & G & W & _).
pose proof(YmX s a ev rec Full D G W)as Fa.
pose proof(YdMz a c ev rec None(proj1 Ma)Ev Fr Account)as Tail.
pose proof(YcvT s a c ev rec rest hp Fr Fa Pa Hi(Old a Pa)(Ycnb a c ev rec Tail))as Ac.
pose proof(Yfqj s s a c ev rec rest Full Span Ac)as Sc.
pose proof Sc as(Dc & Gc & Wc & _).
pose proof(YmX s c ev rec Full Dc Gc Wc)as Fc.
destruct Rc as(St & Fit & Log & Zero).
assert(Bound:forall p q,List.In(p,q)rest ->forall d len,Yef s p d len ->w2n d+len<=scratchStart)
by(intros p q I d len L;specialize(Older p q I d len L);lia).
destruct(Ybv6 s c t Yy8 ev rec rest r hp(or_introl eq_refl)
(YP _ _ _ _ Account Ma)Fr Low Gap St Pc Hi Zero Fit Log Fc(Old c Pc)Bound End Flow)as(Heap & Ct & Last).
split.
{ rewrite <-Target;unfold Yj.
assert(FitA:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite Heap by assumption;apply(proj1(proj2(proj2 Tail)));left;lia. }
left;split;[exact(Yfqj s s c t ev rec rest Full Sc Ct)|].
intros owns Rt;destruct(Pass owns Rt)as(more & Ra0 & Sub).
exists more;exact(conj(Last bs tx msg fence first more(proj2(proj2(proj2 Tail))bs tx msg fence first more Ra0))Sub).
Qed.
End Qbp3.

Module Qbr8.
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

 
Lemma Yb6A {F}(s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop):
mapped s ->Ya s(strlit "child")child ->YG child ->
Ypb s child ->Ybf s child msg ->
YZ s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(Yht,s)=(None,t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Ch Fr Ready Links Rt Bs Tx Msg Call.
destruct Ready as[(A & B)|(bound & account & storage & Access & _)].
- destruct(YaQ YI Yht s)as(k & Debit).
destruct(YcEz s t child k M Ch A B Call Debit)as(_ & Mem & Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Byte & _).
exact(conj(Yiz s t _ _ _ _ _ _ Rt D Byte(fun k _=>Keys k)(fun a _=>Mem a))
(conj(fun b len a _ _=>Mem a)(fun a _=>Mem a))).
- pose proof Rt as(hp & old & fresh & warm & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _).
destruct(YSu s hp bound child msg old fresh warm account storage owns W Group Access Links)as(_ & AR & SR).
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
Bs Tx Msg Body Debit)as(_ & Post & Keep & Write & _).
split.
+ refine(Yiz last(set_locals(locals s)last)_ _ _ _ _ _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
+ split;[exact Keep|].
intros a High;apply Write;intros[A|A];change(w2n hp<=scratchStart)in Hi.
* pose proof(Yay8 _ _ _ AR a A);lia.
* pose proof(Yay8 _ _ _ SR a A);lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdMC(s:S)ev rec(rest:list(word 64*word 64))bs tx msg fence first:=
exists owns,YZ s bs tx msg fence first owns /\
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence) /\
forall p r,List.In(p,r)((ev,rec)::rest) ->forall b len,Yef s p b len ->owns b len.

Theorem YiIP(s t:S)child ev rec rest r hp bs tx msg fence first:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yo s hp ->w2n hp<=scratchStart ->YYm s ev rec ->Ycp s ev rec ->
Ya s(strlit "child")child ->YG child ->
Ypb s child ->Ybf s child msg ->
YdMC s ev rec rest bs tx msg fence first ->
evaluate(Yji,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t msg 32=Yj s msg 32 /\YaQk s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Low Gap Ptr Hi Ready Full Ch Fc Rdy Links(owns & Rt & Bs & Tx & Msg & Older)Run Flow.
pose proof Rt as(h0 & _ & _ & _ & H0 & _ & _ & _ & _ & FM & MF & FH & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-.
refine(Ykbk s t child ev rec rest r hp bs tx msg fence first M Fr Low Gap Ptr Hi Ready Full _ ltac:(lia)_ Run Flow).
- intros p q I b len L.
pose proof Rt as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(proj2(proj2(Bounds b len(Older p q(or_intror I)b len L)))).
- intros a Call.
destruct(Yb6A s a child bs tx msg fence first owns M Ch Fc Rdy Links Rt Bs Tx Msg Call)
as(_ & Keep & High).
split.
{ unfold Yj;apply(Keep fence(w2n first-w2n fence)_ Msg).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact High|split].
+ refine(conj(proj1(evaluate_invariants _ _ _ _ Call))(conj _(conj _ _))).
* intros l(h & H & B);exists h;rewrite(Yavy Yht s a None(proj1 M)(or_introl eq_refl)Call);auto.
* intros w W;pose proof(Yev s ev rec Full)as Pair.
destruct(YxU s ev rec hp w Pair Fr Ptr W)as[Old|[Band|[->| ->]]].
-- destruct(YIC s ev rec hp w Pair Fr Ptr W Old)as(b & len & Seg & Cell).
exact(Keep b len w(Older ev rec(or_introl eq_refl)b len Seg)Cell).
-- apply High;lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
-- apply High;rewrite frame_offset by(first[exact Fr|lia]);lia.
* intros p q I b len L w Cell;exact(Keep b len w(Older p q(or_intror I)b len L)Cell).
+ intros X RX;pose proof(YhY s bs tx msg fence first owns X Rt RX)as Both.
destruct(Yb6A s a child bs tx msg fence first _ M Ch Fc Rdy Links Both
(or_introl Bs)(or_introl Tx)(or_introl Msg)Call)as(Post & _).
exact(ex_intro _ _(conj Post(fun b len(I:X b len)=>or_intror I))).
Qed.
End Qbr8.

Module QaRk.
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
Import Qb9 QGm Qpa Qa27 QY QZ Qap Qf7 Qcc QOg Qac Qmz QcLw QalH Qbr8 QbuI QGU QeX QjA QaR QN Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition Y37 {F}(s:state 64 F)parent prev rest bs tx msg fence first:=
Ycn s bs tx msg fence first((parent,prev)::rest) /\
Yjs s bs tx msg fence first parent.

Definition Yaom {F}(s:state 64 F)bs tx msg fence first:=
exists owns,YZ s bs tx msg fence first owns /\
owns bs 80 /\owns tx 72 /\owns fence(w2n first-w2n fence).

Lemma Yb5Z(s u:T)child rec parent prev rest bs tx msg fence first:
YaK s child rec((parent,prev)::rest) ->
YrE s msg ->Yrv s bs tx msg fence first ->
(forall p q,List.In(p,q)((parent,prev)::rest) ->YG p) ->
YxP s((parent,prev)::rest) ->
YjD s u ->pop_transfer s u parent prev rest bs tx msg fence first ->
Y37 u parent prev rest bs tx msg fence first.
Proof.
intros C Floor Own Frames Pack(High & _) (Full & (D & Grow & W & _) & Pass & _).
pose proof(YmX s u parent prev Full D Grow W)as Next.
destruct(YeR1 s u child rec parent prev rest bs tx msg fence first C Floor Own
(Frames parent prev(or_introl eq_refl))Next(Ya6X s u parent prev Full W)Pass)as(_ & Logs).
split;[|exact Logs].
destruct Own as(owns & Rt & Seg);destruct(Pass owns Rt)as(more & Ru & Sub).
exists more;split;[exact Ru|].
intros p q I b len L.
destruct(Frames p q I)as(P & Roof & _).
destruct(Pack p q I)as(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _).
change scratchEnd with 2965299200 in Roof;change(w2n Yy)with scratchStart in High.
assert(Back:Yef s p b len).
{ refine(YAS s u p tab b len Pub _ _ L).
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
exact(conj(Sub b len(Seg child rec _ C p q(or_intror I)b len(or_introl Back)))
(Floor child rec _ C p q(or_intror I)b len(or_introl Back))).
Qed.

Lemma YheY(en x:T)parent prev rest bs tx msg fence first:
Yl x=Yl(Ye2 en parent prev) ->
Y37 en parent prev rest bs tx msg fence first ->
Y37 x parent prev rest bs tx msg fence first /\
(Yaom en bs tx msg fence first ->YdMC x parent prev rest bs tx msg fence first).
Proof.
intros Eq((owns & R & Seg) & Log).
assert(Pass:Yb1 en x bs tx msg fence first).
{ apply(YeA en(Ye2 en parent prev)x).
- exact(proj1(YayS en parent prev bs tx msg fence first)).
- exact(Ya1 _ _ _ _ _ _ _ Eq). }
assert(Mem:memory x=memory en)by exact(f_equal memory Eq).
assert(Chain:Ycn x bs tx msg fence first((parent,prev)::rest)).
{ exists owns;split;[exact(Pass owns R)|].
unfold Yef,Yj;rewrite Mem;exact Seg. }
split.
- split;[exact Chain|].
unfold Yjs,Yj;rewrite Mem.
intros l data cap Slot Data Size Small Low.
destruct(Log l data cap Slot Data Size Small Low)as(Above & Q & Rq & A).
split;[exact Above|exists Q;exact(conj(Pass Q Rq)A)].
- intros(X & Rx & Bs & Tx & Msg).
destruct Chain as(Q & Rq & A).
exists(fun b n=>X b n \/Q b n).
refine(conj(YhY x bs tx msg fence first X Q(Pass X Rx)Rq)
(conj(or_introl Bs)(conj(or_introl Tx)(conj(or_introl Msg)_)))).
intros p q I b len L;right;exact(proj1(A p q I b len L)).
Qed.
End QaRk.

Module QaJZ.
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
Import Parameters SourceSemantics.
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
Import QgJ Qf8 Q4A.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.

Import QKh.
Import Qii Qmy.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.

Import Qeu Qng QQ0 Qg6 Qb7.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.

Import QHU QgD QcC.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma Y3V {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
YaV t bs pl rows n bo arr tx log builder ->
forall hp stop,Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group(_ & _ & _ & _ & _ & _ & _ & _ & G1 & G2 & _)hp stop H P Le Dom Byte Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite G1 in B;injection B as <-;rewrite G2 in U;injection U as <-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(Yd4M s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Yd4M s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
Theorem Yfn6 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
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
Ycs bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
(Yau en ->Yau last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)Run Cut.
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
apply(Y3V en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte).
intros h0 x Ph;unfold Yo in Ph;rewrite(proj1 Dir)in Ph;injection Ph as <-;exact(Old x).
Qed.
Import Qah QT QiO QhV Qba.
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Theorem Yhyl input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yau s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
Yau t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(Yhyk bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YbKV Here));exact Nib. }
destruct(Yfn6 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QaJZ.

Module QbAl.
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

Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Local Abbreviation account := (Yh guestFn_get_account).

Import QaJZ QgD QcC.
Theorem YaS7 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yau s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
Yau t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs bs pl rows n bo arr tx log buf extra).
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
destruct(Yhyl input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Yb8 s en eq_refl Links)Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
pose proof(Yb8 z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
Yau mid).
{ destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb LbLinks))].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm & Cm).
split;[exact(YYc b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].

refine(Y3V b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top
(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
exact(conj Lt(conj Ct(Yb8 mid t Result W))).
Qed.
End QbAl.

Module Qadd.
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
Local Abbreviation check := (Yh guestFn_check_transaction).
Local Abbreviation acct := (Yh guestFn_get_account).
Definition checked_account_tail := match Y7J with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example YaSU:Y7J=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yae1:
prefix_target(Yfy "acct")[strlit "sender"]check=Some Y7J /\
arithmetic_prefix(Yfy "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QaV0 Qawo QbTN.

Import Qbl QbAl QgD QcC Qag Qng Qeu Qg6 Qcd.
Lemma YGe {F}(s t:state 64 F):
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yau s ->Yau t.
Proof.
intros Data Dom Byte Links bs tx B T.
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as G.
rewrite G in B,T;destruct(Links bs tx B T)as(Fl & Fields & hp & r & H & (D & Cell) & R & W).
split;[apply(Yhg s t tx Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;exact(YAf s t tx spec Data Dom Byte(Fields spec I)).
- exists hp,r;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(Yhs s t hp r Mem Dom Byte R)W)].
Qed.
Theorem Yhyr input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y6B s tx h ->
query_owned regions key ->Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
Yau s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
Ya next(strlit "sender")key /\YB2 next tx key /\
Ycs bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\Yau next.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yae1 as(Prefix & Pure).
destruct(YgP _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(Yjy _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(Y4V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YbyR input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite YaSU in Sub,Seen.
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
split;[|exact(Yb8 mid q eq_refl Keep)].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Qadd.

Module QaFl.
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
Import QaA QbT QGw QaCN QaAq Qpa QaAp QT QU Qiu Qqa QbY QQ Qab QJ Qac Qub Q8g QpP QaG QN Qaq QIP QcC Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YkjR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret:
let Tables:=fun u:state 64 F=>Yak u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Tables s ->Yau s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(Yh guestFn_set_code)s YiA en /\
mapped en /\Tables en /\Yau en /\
Ya en(strlit "h")hp /\Ya en(strlit "code_len")len /\
Ya en(strlit "code")ptr /\Ya en(strlit "addr")key /\
(forall a,Yct hp 32 a ->YA hp 32 a) /\
Yanb s en bs tx msg fence first hp /\Yfe s en tx msg /\Yqj s en bs tx msg /\
YjD s en /\YDA s en bs tx msg fence first /\
evaluate(YiA,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Tables M R Links Code Len Addr Scratch Low Run.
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
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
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
End QaFl.

Module Qacu.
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
Import QaA QgD QbT QGw QaAq QakH Qb9 Qpa Q9Y QaG1 QaAp QY QT QU Qqa QbY QQ Qab QJ QaW Qac QAv QaFl Qh5 Qaa QaG QN Qaq QIP Qbo QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Publish.
Context {F:Type}(bs tx msg fence first:word 64).
Definition YZ7(s t:state 64 F):Prop:=
Yau t /\Yaen s t /\Yb1 s t bs tx msg fence first /\
YDA s t bs tx msg fence first /\Yfe s t tx msg.

Definition Yaxz(s t:state 64 F)hash:Prop:=
YZ7 s t /\Yanb s t bs tx msg fence first hash.

Lemma YakL(s x y:state 64 F)hash:
Yaxz s x hash ->YZ7 x y ->Yaxz s y hash.
Proof.
intros((_ & H & P & W & C) & Hash)(L & H' & P' & W' & C').
split;[|intros owns T;exact(P' _(Hash owns T))].
exact(conj L(conj(Ye6I s x y H H')
(conj(YeA s x y _ _ _ _ _ P P')
(conj(Ya9s s x y bs tx msg fence first P W W')
(Ygn s x y _ _ C C'))))).
Qed.

Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YgHQ pl rows n bo arr log builder(s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
YbY s st pad frontier ->w2n frontier<=w2n bs ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->
mapped x ->Yaxz s x hash ->(forall a,Yct hash 32 a ->YA hash 32 a) ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->YZ7 x y) ->
(forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Yaxz s x hash ->Ya x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->YZ7 x y) ->
YZ7 s t.
Proof.
intros M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YkjR s t bs pl rows n bo arr tx log builder msg fence first ptr len key st pad frontier ret
M R Links Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & Ext & High & Preserved & Updates & Back).
assert(Initial:Yaxz s en hp).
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
pose(I:=fun x=>Yaxz s x hp).
assert(Current:forall x,I x ->Yak x bs pl rows n bo arr tx log builder msg fence first).
{ intros x((_ & _ & P & _) & _);exact(P(YR bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as((L & _) & _).
apply(YakL s x y hp Px).
refine(conj(Yb8 x y E L)(conj(YKg x y(Ymc x y E))
(conj(Ya1 x y _ _ _ _ _ E)(conj _
(Ygl x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(YcBd en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates Initial).
- intros x Px;destruct(Current x Px)as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
apply(YakL s x y hp Px).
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
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(YakL s x y hp Px(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(YakL s x y hp Px(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty)). }
exact(proj1(Move fin t(YP _ _ _ _ Run M)Back Pfin)).
Qed.
End Publish.
End Qacu.

Module QapN.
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
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QY QT QDp QCT QU QQ Qab QJ Qac Qag Qacu QaDR QaG QmP QN QcC.
Open Scope N_scope.
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation jset := (Yh guestFn_jset).
Local Lemma lookups:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

Section Commit.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@YZ7 F bs tx msg fence first.

Lemma YbMD(x y:state 64 F):
Yau x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros L E D B.
assert(Gl:globals y=globals x)by exact(f_equal snd E).
assert(Mem:memory y=memory x)by exact(f_equal fst E).
refine(conj(YGe x y E D B L)(conj _(conj _(conj _(conj _(Y3O x y tx E D B)))))).
- intros sp _;split;[intros;now rewrite Mem|split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]]].
- intros owns R;exact(Yiz x y bs tx msg fence first owns R D B ltac:(intros;now rewrite Gl)ltac:(intros;now rewrite Mem)).
- intros X R b len O Lb a C;now rewrite Mem.
- unfold Yj;now rewrite Mem.
Qed.

Lemma Yb7i(s x y:state 64 F):Step s x ->Step x y ->Step s y.
Proof.
intros(_ & H & P & W & C)(L & Hy & Py & Wy & Cy).
exact(conj L(conj(Ye6I s x y H Hy)
(conj(YeA s x y bs tx msg fence first P Py)
(conj(Ya9s s x y bs tx msg fence first P W Wy)(Ygn s x y tx msg C Cy))))).
Qed.

Theorem YdNV(s t:state 64 F)key ret pl rows n bo arr log builder:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ya s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y) ->
Step s t.
Proof.
intros M R Links Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y).
assert(Lift:forall x,Step s x ->P x).
{ intros x Sx y E D B;exact(Yb7i s x y Sx(YbMD x y(proj1 Sx)E D B)). }
assert(Pt:P t).
{ refine(YYz s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as Sx.
assert(Next:Step x y ->P(Yl y)).
{ intros Sy;exact(Lift y(Yb7i s x y Sx Sy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(_ & _ & Pass & _);destruct(Pass(YR bs pl rows n bo arr tx log builder fence first)R)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YyG s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yx3 s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;exact(YbMD s y Links E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Commit.
End QapN.

Module QaEj.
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
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Open Scope N_scope.
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.

Section Clear.
Context {F:Type}(bs tx msg fence first:word 64).
Let Step:=@YZ7 F bs tx msg fence first.
Definition clear_effect(s t:state 64 F):Prop:=
Step s t /\Yj t tx 32=Yj s tx 32.

Lemma Ydnp(s x y:state 64 F):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
clear_effect s x ->clear_effect s y.
Proof.
intros D M B(X & Cell).
split;[exact(Yb7i bs tx msg fence first s x y X
(YbMD bs tx msg fence first x y(proj1 X)D M B))|].
rewrite <-Cell;unfold Yj;now rewrite(f_equal fst D:memory y=memory x).
Qed.

Theorem YkjN(s t:state 64 F)ret:
mapped s ->Yau s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
(forall b u v value,
(b=Yh guestFn_htab_set \/b=Yh guestFn_sk_make \/b=Yh guestFn_jdel) ->
reached clear_storage s b u ->mapped u ->clear_effect s u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->clock t<=clock v ->clear_effect u v) ->
clear_effect s t.
Proof.
intros M L Run Writer.
refine(YbKI s t(clear_effect s)ret M Run _ _ _ _).
- intros x y E;exact(Ydnp s x y(f_equal(@Yx _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros x y _;exact(Ydnp s x y).
- intros b u v value Kind At Eval Prev.
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct(Writer b u v value Kind At(path_mapped _ _ _ _ M At)Prev Eval Time)as(Post & Cell).
exact(conj(Yb7i bs tx msg fence first s u v(proj1 Prev)Post)(eq_trans Cell(proj2 Prev))).
- exact(conj(YbMD bs tx msg fence first s s L eq_refl eq_refl eq_refl)eq_refl).
Qed.
End Clear.
End QaEj.

Module QaFm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgD QGw QbXZ Qb9 Q9Y Qb2W QY QT QX0 Qa2 QU QdI QZ QaD QQ Qab QJ Qac QbW Qb9A Qub QaEj QapN Qh5 Q81 Qjo Qim QaGw QkQ QaG QaR QN Qaq Qar QaO Qad Qbm QaT Qcd QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YfD3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ybt s log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(J & Cap)Before After Slot T K Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YH)by(left;left;right;right;right;left;right;split;reflexivity).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Ybko(Yh guestFn_jdel)s s t bs pl rows n bo arr tx log builder msg fence first tab key ret M R Before After J Cap T K(reached_root _ _)Run)
as[Early|(en & fin & rv & At & Ev & Ft & Pen & Te & _ & Fields & _ & hp & next & H & Hen & Aln & Span & BG & TG & _ & _ & De & Be & Jf)].
{ exact(conj(YbMD bs tx msg fence first s t Links Early Dom Byte)
(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Early))). }
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Pen as(h0 & _ & _ & _ & _ & _ & Lim & _ & TF & FM & Top & Fit & Bs & Ts & _).
assert(Se:Yj en tx 32=Word tab)by(rewrite Fields by lia;exact Slot).
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first hp next base log YH 0 R H Hen
(proj1 Span)(or_intror(conj Before After))(or_introl Own)BG TG De Be(N.le_0_l _)(or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h & outer & Ptr & Val & Rs).
change(Yj en tx 32=Word(Yv outer))in Val.
assert(A:tab=Yv outer)by congruence;subst tab.
unfold Yo in Ptr;rewrite Hen in Ptr;injection Ptr as <-.
assert(Target:exists h q,Yo en h /\Yv q=Yv outer /\YaM en h q)
by(exists next,outer;auto).
assert(Pres:Yb1 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Yp6 s bs tx msg fence first extra base Rt R)as Both.
apply(Yd4 en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YU5 s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:assumption. }
pose proof(YcNU en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
pose proof(Yu7 en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall X,YZ s bs tx msg fence first X ->
forall b len a,X b len ->w2n tx<=w2n b ->YA b len a ->memory t a=memory s a).
{ intros X Rx b len a O Low C.
destruct(Pres X Rx)as(h2 & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
destruct(Ybg en tx _ _ spec Tx Member)as(pre & item & post & Fresh & ((_ & Sl) & _)).
change(Yj en tx 32=Word(Yv item))in Sl;rewrite Se in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd & Clear).
assert(item=outer)by(apply(Ya6 en h2 next item outer Rd(proj1 Rs));congruence).
subst item;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Clear b len c k O Hit);unfold YA,YS in *;lia.
- destruct Rx as(h3 & _ & _ & _ & P3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in P3;rewrite H in P3;injection P3 as <-.
destruct(Bounds b len O)as(_ & _ & End);apply Jf;unfold YA in C;lia. }
assert(P:Yo t next).
{ change(Yo(Yl t)next);rewrite Ft;change(Yo fin next).
unfold Yo;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
split.
2:{ unfold Yj;apply(Keep base R tx 72);[left;right;auto|lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h0);lia);lia. }
split.
- apply(Yb8 fin t Ft).
exact(YeRi en fin bs tx msg fence first base spec _ rv Pen
ltac:(left;left;left;auto)ltac:(left;right;auto)L Member Se Me Te Ev).
- split;[|split;[|split]].
+ apply YKg;split.
* intros a Hi;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c & len & Seg & C0);pose proof(Yil en next outer c len Rs Seg);unfold YA in C0;lia.
* split.
-- intros k I;

exact(YbD k _(Ybw k 10)(Yh guestFn_jdel)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run).

-- split;[exact Dom|].
intros low(h & Ph & Rg);unfold Yo in H;rewrite H in Ph;injection Ph as <-.
exists next;split;[exact P|lia].
+ exact(YeA s fin t bs tx msg fence first(YeA s en fin bs tx msg fence first Pres Del)
(Ya1 fin t bs tx msg fence first Ft)).
+ intros X Rx b len O Low a C;exact(Keep X Rx b len a O ltac:(lia)C).
+ refine(Ygn s en t tx msg
(YboF s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(Ygn en fin t tx msg _(Ygl fin t tx msg Ft)).
exact(YbVl en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)
Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
Qed.
End QaFm.

Module QaFn.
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
Import QaA QaZ7 Qb9 Q9Y QY QT Qdl QZ QdL QQ Qa6 Qub QaEj QaG QN Qaq Qaz Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YfEb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Yah bs tx ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros M R Links(Lo & Hi)Key Run.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(Yjn s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(T:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold YA in C;try lia.
assert(O:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YS in Away;lia. }
split.
2:{ unfold Yj;apply W;rewrite Yq by lia;lia. }
split.
- refine(YMx s t bs tx msg fence first hp hp _(YE bs)64 0 R H T(N.le_refl _)
(or_intror(conj Lo Hi))ltac:(left;left;left;right;right;right;left;left;left;split;reflexivity)
ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ _ Off;apply W;lia.
- split;[|split;[|split]].
+ apply YKg;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
+ exact(YXT s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
+ intros owns Rt b len O Lb a C;apply W;unfold YA in C;lia.
+ exact(YarJ s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
Qed.
End QaFn.

Module QaFo.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qa9y Q9Y QY QT QX0 QU QZ QQ QbW QaNm QaEj Qh5 QxQ QaG Qac0 QaR QN Qaq Qar QcHZ Ql2 Qaz QaO Qad QaT QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YfEc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab ret:
let key:=YE bs in
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->w2n key+59<=w2n tx ->
Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
clear_effect bs tx msg fence first s t.
Proof.
intros key M R Links Gap Slot T K V Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & Top & Fit & Bs & Ts & _ & Tx & _ & Group & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
destruct(Rows spec Member)as(h & r & Ptr & Val & Tr).
change(Yj s tx 24=Word(Yv r))in Val.
assert(A:Yv r=tab)by congruence.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YCD _ _ _ 2%nat spec Tx eq_refl)as(q & AtQ & (_ & Eq) & Width & _).
change(Yj s tx 24=Word(Yv q))in Eq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Id:r=q)by(eapply(Ya6 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;change(Yas r=52)in Width.
assert(Q:Y6k s tab key).
{ exists hp,r;refine(conj H(conj A(conj Tr(or_intror _)))).
apply(YeMj s hp r key Tr).
pose proof(Fields spec tab Member Slot);rewrite A,Width;lia. }
assert(L:Yau t).
{ exact(YaCZ s t bs tx msg fence first base false spec tab key(n2w 1)ret R
ltac:(left;left;left;auto)ltac:(left;right;auto)Links ltac:(discriminate 1)Member Slot M T K V(or_introl Q)Run). }
assert(Post:forall extra,YZ s bs tx msg fence first extra ->
YZ t bs tx msg fence first extra /\
(forall b len a,extra b len ->YA b len a ->memory t a=memory s a)).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
destruct(Yc3k s t bs tx msg fence first spec tab key(n2w 1)ret both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
M(Yp6 s bs tx msg fence first extra base Rt R)Member Q Slot T K V Run)as(Fin & Keep & _).
split;[exact(Yd4 t bs tx msg fence first both extra(fun b len I=>or_introl I)Fin)|].
intros b len a O;exact(Keep b len a(or_introl O)). }
pose proof(w2n_lt hp)as Dim.
split.
2:{ unfold Yj;apply(proj2(Post base R)tx 72);[left;right;auto|unfold YA;rewrite Yq by lia;lia]. }
refine(conj L(conj _(conj(fun X G=>proj1(Post X G))(conj _ _)))).
- destruct(Yoy s t hp ret M H Al Lim Run)as(Keys & top & P & _ & Grow).
apply YKg;split.
+ rewrite <-A in T;exact(YJ9 s t hp r key(n2w 1)ret(proj1 Tr)H Lim M T K V Run).
+ split;[intros k I;apply Keys;cbn[Ywm map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h & Ph & Rg);unfold Yo in Ph;rewrite H in Ph;injection Ph as <-.
exists top;split;[exact P|lia].
- intros X G b len O _ a;exact(proj2(Post X G)b len a O).
- split.
+ unfold Yj;apply(proj2(Post base R)fence(w2n first-w2n fence));[right;auto|].
unfold YA;rewrite Yq by lia;lia.
+ intros _;destruct(proj1(Post base R))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & D & _).
split;apply(proj1(proj2(L bs tx B D)));cbn;auto 10.
Qed.
End QaFo.

Module QyD.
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
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.

Definition YaQu {F}(start:state 64 F):Prop:=
forall en t bs pl rows n bo arr tx log builder msg fence first ret,
reached QG.entry_call start clear_storage en ->mapped en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yau en ->Ybt en log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
YZ7 bs tx msg fence first en t.

Theorem YaT0 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YaQu(set_clock k s0).
Proof.
intros D en t bs pl rows n bo arr tx log builder msg fence first ret Root M R Links(J & Cap)Before After Run.
pose proof R as(h & _ & _ & _ & _ & _ & Lim & BL & TL & MF & Ff & Fh & Bs & Ts & _).
set(key:=YE bs).
destruct(YbWc input ctxt s0 k en clear_storage en bs tx log D Root(reached_root _ _)Bs Ts J BL)as(Buf & Gap).
fold key in Gap.
assert(Low:w2n bs+80<=w2n key)by(apply YlI;lia).
refine(proj1(YkjN bs tx msg fence first en t ret M Links Run _)).
intros b u v value Kind At Mu((Lu & _ & Pu & _) & Cell)Eval _.
pose proof(Pu(YR bs pl rows n bo arr tx log builder fence first)R)as Ru.
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tu & _).
pose proof(proj1 M)as Code.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
- destruct(YZb en u tx Code At Tu)as(tab & arg & _ & Field & T & K & V).
pose proof(reached_mark_key en u key Code Buf ltac:(pose proof(w2n_lt tx);lia)At)as Key.
exact(YfEc u v bs pl rows n bo arr tx log builder msg fence first tab value Mu Ru Lu ltac:(fold key;lia)Field T Key V Eval).
- refine(YfEb u v bs pl rows n bo arr tx log builder msg fence first value Mu Ru Lu(conj Low(N.le_trans _ _(w2n tx)Gap ltac:(lia)))_ Eval).
rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto].
- destruct(YVF en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
refine(YfD3 u v bs pl rows n bo arr tx log builder msg fence first tab arg value Mu Ru Lu _ Before After(eq_trans Cell Slot)Tab Arg Eval).
split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
Qed.
End QyD.

Module QP7.
Import Base Classical.
Import words.
Import panSem.
Import QaG Qbm QbW QrT QKh Qhk QeR QcC Qng Qeu QaT QaO Qad Qaz QY QaI Qa9 Qcd Qar.
Open Scope N_scope.
Import ListNotations.

 
Lemma Yu5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->w2n(YE bs)+59<=w2n tx ->
YdG s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros R Links Gap;split;[exact R|].
destruct R as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Bind & _ & Group & _).
destruct(Links bs tx B T)as(Order & Fields & Block).
assert(Row:forall spec,List.In spec tx_rows ->
exists item,Yaj s tx(record_offset spec)(Yv item) /\
YaM s hp item /\Yas item=record_key_size spec).
{ intros spec I.
destruct(Ybg s tx tx_rows fresh spec Bind I)as(pre & actual & post & Ord & Slot & Width & _).
assert(J:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual J))as Ready.
destruct(Fields spec I)as(top & r & H & V & Tr).
assert(E:actual=r)by(apply(Ya6 s hp top actual r Ready(proj1 Tr));
pose proof(proj2 Slot)as WordAt;rewrite V in WordAt;now injection WordAt).
subst r;exists actual;refine(conj Slot(conj(conj Ready(proj2 Tr))Width)). }
split.
- assert(I:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Row _ I)as(item & Slot & Tr & Width).
exists hp,item;refine(conj Ptr(conj Slot(conj Tr(conj Width _)))).
pose proof(Order _ _ I(proj2 Slot));lia.
- split;[|exact Block].
destruct(Row(Build_record_table 8 20 24 32) (or_introl eq_refl))as(item & Slot & Tr & Width).
exists hp,item;exact(conj Ptr(conj Slot(conj Tr Width))).
Qed.
End QP7.

Module Qa0l.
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
Import QbL Qbci QhC Qa1U QAs QbOL Q9Y QT QU Qan QTN Qaj Qhk QQ Qc2 Qab Qai QL2 QJ QaW QP7 Qe4 Qnu Qaa QaG QN QoD QG Qaz QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YkjO input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=Yh guestFn_get_account in
reached QG.entry_call start opt en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yau en ->Ya en(strlit "addr")target ->Yb4 en bs tx msg fence first target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yau t /\Yaen en t /\Yrk en t bs tx msg fence first /\Yahi en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yu5 en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
destruct(YekM input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))Key New Floor Run Time)
as(((h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) & (_ & BI) & Ft & Rt) & Pass & Rec).
split.
{ intros b u E G;rewrite B in E;rewrite T in G;injection E as <-;injection G as <-;auto. }
split;[|exact(conj Pass Rec)].
destruct(YkJ en bs tx msg fence first target New(proj2(proj2 Ix)))as(TK & _).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yahb input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
pose proof Run as Whole.
pose proof(reached_root opt en)as Site.
unfold opt in Site,Run;rewrite Yvf in Site,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc2.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ynf en e tx 8 20 target eq_refl TK)as Tk.
pose proof(Yn _ _ _ _ _ _ Root Read)as AtOpt.
pose proof(YaN _ _ _ _ Read)as Bound.
rewrite Run in Bound;change(clock t<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
assert(Low:lower<=clock z)by lia.
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(Yh2 en e bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)).
intros p P0;split.
- intros a A B0;rewrite HighK by exact A.
exact(Ya8v input ctxt s0 k e z target result a p lower bs pl rows n bo arr tx log builder msg fence first
D AtOpt Re Tk K P0 B0 A U P Get0 Low).
- split.
+ intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
* rewrite P0;exact(YJO en t p rv Me P0 Whole).
* apply(Ysn en t _(proj1 Me)Whole);cbn in I;intuition congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Whole))|].
intros low A;exact(Yarg en t low rv(proj1 Me)A Whole).
Qed.
End Qa0l.

Module QaY7.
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
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y QT QU Qan Qaj Qvz Qnl Qhk QQ QbZ Qab Qai QJ Qag QaKP QP7 Qa0l Qaa QaG QN QdY QG Qaz QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YkjQ input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let opt:=Yh guestFn_get_account in
reached QG.entry_call start opt en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yau en ->Ya en(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yau t /\Yaen en t /\Yrk en t bs tx msg fence first /\Yfe en t tx msg.
Proof.
intros D start opt Root U P Floor Gap R Links Key New Run Time.
pose proof(Yu5 en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
assert(Q:Yabm en bs tx target).
{ destruct New as[S|N];[now left|right;exact(YkJ en bs tx msg fence first target N(proj2(proj2 Ix)))]. }
pose proof(proj2(YeXA input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Run Time Floor target Q Key Ix))as Records.
destruct New as[Sep|Made].
2:{ destruct(YkjO input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key Made Run Time)as(L & H & Pass & _).
exact(conj L(conj H(conj Pass Records))). }
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
assert(Mode:YdQ en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target Ix Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2 Ix))Mode)as(Tx & Bl).
split.
2:{ exact(conj(Yf3y input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first target
D Root(path_mapped _ _ _ _ Map Root)R Tx Key U P Run Time)
(conj(YgNe input ctxt s0 k en t target lower bs pl rows n bo arr tx log builder msg fence first rv
D Root U P Ix Key(or_introl Sep)Floor Run Time)Records)). }
assert(Post:Ybu t bs pl rows n bo arr tx log builder msg fence first).
{ refine(YKR input ctxt s0 k opt en en t rv
(fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first)D Root
(reached_root _ _)(conj R(conj(proj2(proj2 Ix))(conj Fields Rows)))_ _ _ _ Run).
- intros u w Frame L.
exact(Yeb u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live & Indexes & Ord & L)Heap.
exact(YrL u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord L Heap).
- intros u w v At Fr Ad L Body.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
exact(Yb9n input ctxt s0 k u w v lower bs pl rows n bo arr tx log builder msg fence first target
D(Yn _ _ _ _ _ _ Root At)U P ltac:(lia)L Floor(Ad target Key)Sep Body). }
destruct Post as((h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) & (_ & BI) & Ft & Rt).
intros b u E G;rewrite B in E;rewrite T in G;injection E as <-;injection G as <-;auto.
Qed.
End QaY7.

Module QyB.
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
Import QhC QT QU Qan Qnl Qai QJ QaY7 Qacu QaG QN QG Qaz QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YasD {F}(start:state 64 F)lower:=
forall en t target rv bs pl rows n bo arr tx log builder msg fence first,
reached QG.entry_call start(Yh guestFn_get_account)en ->
w2n YF<=w2n bs ->w2n(YE bs)+59<=w2n tx ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yau en ->Ya en(strlit "addr")target ->
(YcL bs target \/Yb4 en bs tx msg fence first target) ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ7 bs tx msg fence first en t.

Lemma YaVL input ctxt s0 k lower bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=bound ->YasD start bound.
Proof.
intros D start U P Le en t target rv bs pl rows n bo arr tx log builder msg fence first Root Floor Gap R Links Key New Run Time.
destruct(QaY7.YkjQ input ctxt s0 k en t target rv lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Floor Gap R Links Key New Run(N.le_trans _ _ _ Le Time))as(L & H & Pass & C).
refine(conj L(conj H(conj _(conj _ C)))).
- intros X G;exact(proj1(Pass X G)).
- intros X G;exact(proj2(Pass X G)).
Qed.
End QyB.

Module Qa0m.
Import Parameters SourceSemantics.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgD QbT QGw QaAq Qci9 QcFK QbXZ Qb9 QaAp QaWZ QTB QY QT QX0 QU QdI QZ QaD QQ Qab QJ Qub QaNm Qalx QaKj Qh5 Q81 Qie QaG QaR QN Qaq Qar QaO Qad QaT QcC.
Import QbKl QhC Qa9y Qnl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition journal_row(codeWrite:bool):=if codeWrite then Y2W else Build_record_table 16 20 24 32.
Definition Ygd8 {F}(s:state 64 F)bs tx msg fence first key(codeWrite:bool):Prop:=
if codeWrite then
(exists owns,YZ s bs tx msg fence first owns /\owns key 32) /\
(forall a,Yct key 32 a ->YA key 32 a)
else YcL bs key \/Yb4 s bs tx msg fence first key.

Lemma YkjT {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ygd8 s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybt s log ->
Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Yau t /\Yb1 s t bs tx msg fence first /\Yfe s t tx msg /\
YDA s t bs tx msg fence first /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M R Links Input Before After(J & Cap)Slot T K V Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YCk(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yo en next)by(unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ge,!FLOOKUP_UPDATE;reflexivity).
assert(Pre:forall X,YZ s bs tx msg fence first X ->X log YH ->
YZ en bs tx msg fence first X).
{ intros X Xs O;refine(YU5 s en bs tx msg fence first hp next X log Xs H Hen Aln Span Before After O BG TG De Be _).
intros a End;apply Jf;left;exact End. }
pose proof(Pre base R Own)as Pen.
pose proof Pen as(h0 & os & fs & ws & Ptr & _ & _ & Bl & Tx & Fm & Mf & Fh & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first hp next base log YH 0 R H Hen
(proj1 Span) (or_intror(conj Before After)) (or_introl Own)BG TG De Be(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ End Away;apply Jf;[now left|lia]. }
assert(Member:List.In(journal_row codeWrite)tx_rows)by(destruct codeWrite;cbn;auto 10).
assert(Se:Yj en tx(record_offset(journal_row codeWrite))=Word tab).
{ pose proof R as(h1 & _ & _ & _ & H1 & _ & _ & _ & T1 & F1 & F2 & F3 & _).
unfold Yo in H1;rewrite H in H1;injection H1 as <-.
rewrite <-Slot;unfold Yj;apply Jf;[left|];destruct codeWrite;cbn[record_offset journal_row Y2W];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(proj1(proj2(L bs tx Bs Ts)) (journal_row codeWrite)Member)as(hr & r & Pr & Sr & Tr).
change(Yj en tx(record_offset(journal_row codeWrite))=Word(Yv r))in Sr.
assert(A:Yv r=tab)by congruence.
unfold Yo in Pr;rewrite Hen in Pr;injection Pr as <-.
assert(Entries:Yb1 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Pre both(Yp6 s bs tx msg fence first extra base Rt R) (or_intror Own))as P.
exact(Yd4 en bs tx msg fence first both extra(fun b len I=>or_introl I)P). }
assert(Undo:Y6k en tab key).
{ destruct codeWrite.
- destruct Input as((X & Rx & O) & Q).
exact(YeRf en tab key(YbxR en tab key
(YcSx en bs tx msg fence first X tab next r key(Entries X Rx)O Q Se Hen A Tr))).
- exists next,r;refine(conj Hen(conj A(conj Tr _))).
refine(account_query en bs tx msg fence first base tab next r key Pen(proj1(L bs tx Bs Ts))_ Se Hen A Tr).
destruct Input as[Early|Held];[now left|right;exact(Yb2 s en bs tx msg fence first key Entries Held)]. }
split.
{ apply(Yb8 fin t Ft).
refine(YaCZ en fin bs tx msg fence first base false(journal_row codeWrite)tab key value rv Pen
ltac:(left;left;left;auto)ltac:(left;right;auto)L ltac:(discriminate 1)Member Se Me Te Ke Ve(or_introl Undo)Ev). }
assert(Post:forall extra,YZ s bs tx msg fence first extra ->YZ fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(Yp6 s bs tx msg fence first extra base Rt R))as P.
destruct(Yc3k en fin bs tx msg fence first(journal_row codeWrite)tab key value rv both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
Me P Member Undo Se Te Ke Ve Ev)as(Fin & _).
exact(Yd4 fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YUd fin t bs tx msg fence first extra Ft(Post extra Rt)).
- split.
+ pose proof Pen as Re.
refine(Ygn s en t tx msg
(YboF s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(Ygn en fin t tx msg _(Ygl fin t tx msg Ft)).
refine(YbVl en fin bs pl rows n bo arr tx log builder msg fence first
(journal_row codeWrite)tab rv Re(Post base R)
Member ltac:(intros spec[->| ->];destruct codeWrite;cbn;lia)Se Me Te _).
left;exists key,value;auto.
+ split.
* intros X G b len O Low a C.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value a
M R Before After J Cap Member Slot T K V(reached_root _ _)Run(ex_intro _ X(ex_intro _ b(ex_intro _ len(conj G(conj O(conj(or_introl Low)C))))))).
* exact(Yff7 _ s s t bs pl rows n bo arr tx log builder msg fence first(journal_row codeWrite)tab key ret value
M R Before After J Cap Member Slot T K V(reached_root _ _)Run).
Qed.
End Qa0m.

Module QazN.
Import QaO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbT QaAq Q9Y QY QT QU QdI QaD QQ Qab QJ Qa0m Qacu Qh5 Qie QaG QN Qaq Ql2 Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YcwD {F}(s t:state 64 F)codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Ygd8 s bs tx msg fence first key codeWrite ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybt s log ->
Yj s tx(record_offset(journal_row codeWrite))=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YZ7 bs tx msg fence first s t.
Proof.
intros M R Links Input Before After Names Slot T K V Run.
destruct(YkjT s t codeWrite bs pl rows n bo arr tx log builder msg fence first tab key value ret
M R Links Input Before After Names Slot T K V Run)as(Lt & Pass & Records & W & High).
refine(conj Lt(conj(YKg s t _)(conj Pass(conj W Records)))).
destruct Names as(Journal & Cap).
destruct R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & _ & _ & _ & Gr & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YCk(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit Journal Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ M AtE)as Me.
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byt & _).
destruct(Yoy en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys & top & P & _ & Grow).
split;[exact High|].

split.
+ intros k I;rewrite(f_equal globals Ft:globals t=globals fin);rewrite Keys by(cbn[Ywm map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+ split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low(h & Ph & Rg);unfold Yo in H;rewrite H in Ph;injection Ph as <-.
exists top;split;[unfold Yo;rewrite(f_equal globals Ft:globals t=globals fin);exact P|lia].
Qed.

Lemma YdNU {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yak origin bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->Yanb origin s bs tx msg fence first key ->
(forall a,Yct key 32 a ->YA key 32 a) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybt s log ->
Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YZ7 bs tx msg fence first s t.
Proof.
intros M Orig Links Hash Q Before After Names Slot T K V Run.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(both:=fun b len=>base b len \/(b=key /\len=32)).
pose proof(Hash base Orig)as Both.
refine(YcwD s t true bs pl rows n bo arr tx log builder msg fence first tab key value ret M
(Yd4 s bs tx msg fence first both base(fun b len I=>or_introl I)Both)Links _ Before After Names Slot T K V Run).
split;[exists both;split;[exact Both|right;split;reflexivity]|exact Q].
Qed.
End QazN.

Module QakJ.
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
Import QDE Qkh Q2r Q6g Qpa Qa1b QY QZ Qap Qf7 QbS Qjz QalH QafS QaS QeX QjA QN QnQ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition YbFy {F}(en mid:state 64 F) (child:word 64):=
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) /\
(forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k).

Lemma YenU {F}(en mid:state 64 F)child(rec:word 64):
YG child ->w2n rec<=w2n child ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory en a) ->
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)k=FLOOKUP(globals en)k) ->
YbFy en mid child.
Proof.
intros Fc Low H K;split;[intros a Above;apply H;[lia|apply YJ6;auto]|].
intros k I;apply K;cbn in I|-*;tauto.
Qed.

Lemma YbFz(en mid:T)child parent prev rest bs tx msg fence first:
(forall p r,List.In(p,r)((parent,prev)::rest) ->
YG p /\w2n child+280<=w2n r /\Ycp en p r) ->
YbFy en mid child ->
memaddrs mid=memaddrs en ->
(forall low,YaG low(globals en) ->YaG low(globals mid)) ->
YeG en mid bs tx msg fence first ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->YaJb en mid p) ->
pop_transfer en mid parent prev rest bs tx msg fence first /\
forall p r,List.In(p,r)rest ->forall b len,Yef mid p b len ->Yef en p b len.
Proof.
intros Pack(High & _)D Grow Pass Park.
destruct(Pack parent prev(or_introl eq_refl))as(Fr & Low & Full).
assert(Span:YQR en en mid parent rest).
{ refine(conj D(conj Grow(conj _(fun p r I b len=>Park p r(or_intror I)b len)))).
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Q;pose proof(Yev en parent prev Full)as Pair.
destruct(YaXP en parent prev hp Pair H Fr q Q)as[Below|Above].
- destruct(YIC en parent prev hp q Pair Fr H Q Below)as(b & len & Part & Cell).
exact(Park parent prev(or_introl eq_refl)b len Part q Cell).
- apply High;lia. }
assert(Both:forall p r,List.In(p,r)rest ->forall b len,Yef en p b len <->Yef mid p b len).
{ intros p r I b len.
destruct(Pack p r(or_intror I))as((_ & Roof & _) & Base &
(tab & k & n & o & cap & z & w & Pub & _ & (Lo & ON & NK & KT & TE) & _ & Order & _)).
change scratchEnd with 2965299200 in Roof.
assert(Slot:Yj mid p 136=Yj en p 136).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hdr:forall i,List.In i[32;40;48;80] ->Yj mid tab i=Yj en tab i).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply High;
rewrite Yq by(pose proof(w2n_lt p);lia);lia. }
split;[exact(YAS mid en p tab b len(eq_trans Slot Pub) (eq_sym Slot) (fun i J=>eq_sym(Hdr i J)))|
exact(YAS en mid p tab b len Pub Slot Hdr)]. }
split;[exact(conj Full(conj Span(conj Pass(fun p r I b len=>proj1(Both p r I b len)))))|
exact(fun p r I b len=>proj2(Both p r I b len))].
Qed.

Lemma Yck3(x en:T)root stack child rec parent prev rest bs tx msg fence first:
nested_frames root stack((child,rec)::(parent,prev)::rest) ->
YxP x((parent,prev)::rest) ->
YjD x en ->
pop_transfer x en parent prev rest bs tx msg fence first ->
forall p r,List.In(p,r)((parent,prev)::rest) ->
YG p /\w2n child+280<=w2n r /\Ycp en p r.
Proof.
intros N Pack(High & _) (Full & (D & Grow & W & Park) & _)p r I.
destruct(Ylf _ _ _ _ _ N p r I)as(L & Fp).
split;[exact Fp|split;[exact L|]].
destruct I as[E|I].
- injection E as <- <-;exact(YmX x en parent prev Full D Grow W).
- inversion N as[|root0 stack0 parent0 prev0 tail child0 rec0 NP Fr Below Gap];subst.
pose proof Full as(tab & k & n & o & cap & z & w & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(YccC x en root stack0 parent prev rest hp NP
(fun a b J=>Pack a b(or_intror J))H D Grow _
(fun a b c len J=>Park a b J c len)p r I).
intros a A;apply High;change(w2n Yy)with scratchStart.
destruct(YaJ _ _ _ NP)as(((P & _) & _) & _);lia.
Qed.
End QakJ.

Module QaOf.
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
Import Qadd Qkh Qae7 QakH Q6g Qb9 QbpF Qa1b QY QT QU Qcz QZ Qap QaA6 QaE QQ QJ Qag QAv QakJ QeX QjA QmP QN Qaq Qbo QcC Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition publication_frame {F}(en mid:state 64 F)child message bs tx msg fence first(frames:list(word 64*word 64)):=
forall x y rv hp len key,
reached Qcz.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yaa hp(len+n2w 8)%w) ->mapped x ->YD x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
Yb1 en x bs tx msg fence first ->Yau x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y ->
Yj y msg 32=Yj x msg 32 /\YbFy x y child /\YeG x y bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->forall b len,Yef en p b len ->
forall a,YA b len a ->memory y a=memory x a) /\
Yj y child 160=panSem.Word(n2w 0) /\Yau y.

Lemma YkkI(en mid:T)child message bs tx msg fence first frames:
mapped en ->YD en child ->YG child ->
Ycn en bs tx msg fence first frames ->Yau en ->
returned_deposit en en mid child message ->
publication_frame en mid child message bs tx msg fence first frames ->
Yj mid msg 32=Yj en msg 32 /\YbFy en mid child /\YeG en mid bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->YaJb en mid p) /\
Yj mid child 160=panSem.Word(n2w 0) /\Yau mid.
Proof.
intros M A Fr(owns & R & Seg)Links Ret Publish.
pose proof R as(hp & os & fs & ws & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Yb9l en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

assert(Pass:Yb1 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8S en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass
(YsY en x bs tx msg fence first owns _ _ R Step Links)Body MG D B)
as(Target & (Wy & Ky) & Reg & Park & Flag & L).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
{ unfold Yj in Target|-*;rewrite Mem,Target;apply(table_older_words _ _ _ _ Step).
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Room & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- split.
+ intros q Above;rewrite Mem,(Wy q Above);apply(proj1 Safe);[pose proof(proj1 Fr);lia|apply YJ6;auto].
+ intros k I;rewrite Glb,(Ky k I);apply(proj2 Safe);cbn in I|-*;tauto.
- split.
+ intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1 & R1 & Sub).
exists Q1;split;[|exact Sub].
exact(Yiz y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
+ split.
* intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_ & _ & End).
destruct Cell0;lia.
* split;[unfold Yj;now rewrite Mem|exact(YGe y mid MG D B L)].
Qed.
End QaOf.

Module QcLy.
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
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).

Lemma YlS7 {F}(start en mid z:state 64 F)result child message bs pl rows n bo arr tx log builder msg fence first frames:
mapped start ->base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->
reached QG.entry_call start Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(result,z) ->
YasD start(clock z) ->YaQu start ->w2n(YE bs)+59<=w2n tx ->
Ybt en log ->(exists floor,YbH bs tx log bo arr floor) ->
YG child ->(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Ycn en bs tx msg fence first frames ->
(exists key,Yj en message 32=panSem.Word key /\
w2n child+280<=w2n(message+n2w 32)%w /\Yb4 en bs tx msg fence first key) ->
publication_frame en mid child message bs tx msg fence first frames.
Proof.
intros M Base Low Reach End Get Clear Gap Names(floor & Before & Bo & Arr & Tx & _)Fr(sp & Sp & Bound)R(owns & Rt & Seg) (addr & Target & Above & Held)
x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run _ _ _.
pose proof(YaN _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof(Pass(YR bs pl rows n bo arr tx log builder fence first)R)as Rx.
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
assert(Readable:YcL bs key \/Yb4 x bs tx msg fence first key)
by(right;exact(Yb2 en x bs tx msg fence first key Pass Held)).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
assert(E:YZ7 bs tx msg fence first x y).
{ refine(YgHQ bs tx msg fence first pl rows n bo arr log builder x y hp len key _ _ _ rv(clock z)
Mx Rx Links Code Len Addr(Yabk start x M Base(Yn _ _ _ _ _ _ Reach At))
Low Run Time _ _).
2:{ intros b u v w hash[->| ->]Hit Mu Prog Name Body TimeV.
- pose proof Prog as((Lu & _ & Pu & _) & _).
refine(Get u v key w bs pl rows n bo arr tx log builder msg fence first
(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ At Hit))Low Gap
(Pu(YR bs pl rows n bo arr tx log builder fence first)Rx)Lu Name _ Body TimeV).
destruct Readable as[S|N];[now left|right;exact(Yb2 x u bs tx msg fence first key Pu N)].
- pose proof Prog as((Lu & _ & Pu & _) & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
refine(YdNV bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+ intros i j r tab value Site Mi(Li & _ & Pi & _)Slot T K V Ev.
refine(YcwD i j false bs pl rows n bo arr tx log builder msg fence first tab key value r
Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
* destruct Readable as[S|N];[now left|right].
exact(Yb2 u i bs tx msg fence first key Pi(Yb2 x u bs tx msg fence first key Pu N)).
* exact(YlK Qcz.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))Names).
+ intros i j r Site Mi Step Ev.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li & _ & Pi & _).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r
(Yn _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(YlK Qcz.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
intros u v w tab desc hash Hit Mu((Lu & _) & Hash)Q T K V Slot Body _.
refine(YdNU x u v bs pl rows n bo arr tx log builder msg fence first tab hash desc w
Mu Rx Lu Hash Q Before ltac:(lia)_ Slot T K V Body).
exact(YlK Qcz.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ At Hit)Names). }
destruct E as(L & H & P & W & Records).
split;[exact(proj1 Records)|].
destruct(H sp(eq_trans Eq Sp))as(Mem & Keys & _).
destruct Fr as(Floor & Roof & _).
split.
- split;[intros q B;apply Mem;lia|intros k I;apply Keys;cbn in I|-*;tauto].
- split.
+ intros Q T;exists Q;split;[exact(P Q T)|auto].
+ split.
* intros p r I b size B q C;destruct(Seg p r I b size B)as(O & Lo).
exact(W owns(Pass owns Rt)b size O Lo q C).
* split;[|exact L].
rewrite <-Zero;unfold Yj;apply Mem;
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);
rewrite Yq by lia;lia.
Qed.
End QcLy.

Module QaeU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjq QQ Qac QaS QqG QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YaAM {F}(en sn mid:state 64 F):
mapped en ->Yl sn=Yl en ->
evaluate(Yco,sn)=(None,mid) ->
memaddrs mid=memaddrs en /\
forall low,YaG low(globals en) ->YaG low(globals mid).
Proof.
intros M Eq Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal memaddrs Eq))|].
intros low A.
rewrite <-(f_equal globals Eq:globals sn=globals en)in A.
refine(YWE Yco sn mid low _(proj1 Ms)_ _ _ A Run Logic.I);
vm_compute;reflexivity.
Qed.
End QaeU.

Module Qc6J.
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
Import QaRk QalH QbuI QeX QjA QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YfOl(en mid:T)parent prev rest bs tx msg fence first:
pop_transfer en mid parent prev rest bs tx msg fence first ->
(forall p r,List.In(p,r)rest ->forall b len,Yef mid p b len ->Yef en p b len) ->
Y37 en parent prev rest bs tx msg fence first ->
Yaom en bs tx msg fence first ->
Y37 mid parent prev rest bs tx msg fence first /\
Yaom mid bs tx msg fence first.
Proof.
intros(Full & (_ & _ & Keep & _) & Pass & _)Back((owns & R & Seg) & Log) (X & RX & Bs & Tx & Msg).
destruct(Ya6X en mid parent prev Full Keep)as(H & Slot & Tab & Vec).
split.
2:{ destruct(Pass X RX)as(Y & RY & Sub).
exists Y;exact(conj RY(conj(Sub _ _ Bs)(conj(Sub _ _ Tx)(Sub _ _ Msg)))). }
split.
- destruct(Pass owns R)as(more & Ru & Sub).
exists more;split;[exact Ru|].
intros p r I b len Part.
assert(Old:Yef en p b len).
{ destruct I as[E|I];[injection E as <- <-|exact(Back p r I b len Part)].
destruct Full as(tab & k & n & o & cap & z & w & Pub & _).
refine(YAS en mid parent tab b len Pub H _ Part).
intros i J;apply Tab;[now rewrite H|cbn in J;lia]. }
destruct(Seg p r I b len Old)as(O & Low);exact(conj(Sub _ _ O)Low).
- intros l data cap L D C Small Low.
rewrite(Vec l L 0(or_introl eq_refl))in D.
rewrite(Vec l L 16(or_intror eq_refl))in C.
rewrite Slot in L.
destruct(Log l data cap L D C Small Low)as(Above & Q & Rq & A).
destruct(Pass Q Rq)as(Y & RY & Sub).
split;[exact Above|exists Y;exact(conj RY(Sub _ _ A))].
Qed.
End Qc6J.

Module QcLz.
Import QPx.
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
Import QbV Qao QN QT QJ Qaf Qax Q42 Qjb Qa3 QaE.

Import Qce Qagf Qcz Qow.
Local Opaque evaluate Yi.
Local Example finish_lexical_closure:
forallb(YaE YfQF Yme)(functions guestAst)=true /\
forallb(YaE(fun _=>false)Yme)(functions guestAst)=true /\
excludes_site(fun _=>false)Yme Qcz.finish_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfYc {F}(en s:state 64 F):
code en=Yi ->reached Qcz.finish_body en YdO s ->
lreach Qcz.finish_body en YdO s.
Proof.
intros C At;destruct finish_lexical_closure as(M & G & R).
exact(YOv _ _ _ _ _ _ M G R C At eq_refl).
Qed.
End QcLz.

Module QaUK.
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
Import QXP Qpa QdA QmL QY QU Qcz Qow Qm5 QZ Qap Qcc QaE QaL QQ QOg QwA QdX Qqk QwM Qcf QJ Qac QcLz QN Qa3 Qbh Qet QIK Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ybhl {F}(en:state 64 F)child parent:=
Ypb en child /\
(forall ds a,lreach Qcz.finish_body en YdO ds ->memory ds=memory en ->
evaluate(Yc0,ds)=(None,a) ->
parent_fields ds a parent /\exists hp,Yo a hp /\w2n hp<=scratchStart).

Definition Ya7b {F}(en:state 64 F)parent:=
Yge en parent /\Yj en parent 216=panSem.Word(n2w 0) /\
exists hp,Yo en hp /\w2n hp<=scratchStart.

Lemma YdLa {F}(start x en:state 64 F)child rec parent prev rest hp:
YbL start x ->YaK x child rec((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->YG parent ->w2n child<=w2n parent ->
Yo x hp ->w2n hp<=scratchStart ->YjD x en ->
Ya7b en parent.
Proof.
intros(c & r & fs & root & stack & Ex & Nested & Chain & _ & Park & _)
(A & B & Ch) (Zero & _)Fr Above Ptr Limit(High & Keys & _ & Grow).
pose proof(proj1 Ex)as(E & R & _ & Pl).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
apply Bool.andb_true_iff in Park as(Pk & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=232 ->Yj en parent i=Yj x parent i).
{ intros i I;apply High;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- refine(proj1(Ycvg x en child parent prev rest Pl Above Pk _ _)).
+ intros i I;apply Copy;cbn in I;lia.
+ intros k I;apply Keys;cbn in I|-*;tauto.
- split;[rewrite Copy by lia;exact Zero|].
destruct(Grow(w2n hp) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit))))as(h & H & _ & L).
exists h;exact(conj H L).
Qed.

Lemma YdGI {F}(en s v:state 64 F)child parent prev p empty:
mapped en ->mapped s ->reached Qcz.finish_body en YdO s ->
YG child ->YG parent ->w2n child<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl s=Yl(Ye2 en parent prev) ->
Ya7b en parent ->Ybhl en child parent ->
(p=Yji \/p=YkE) ->evaluate(p,s)=(None,v) ->
forall i,Ymm i ->Yj v parent i=Yj s parent i.
Proof.
intros M Ms At Fc Fr Above Low Gap Ev Cur Ch Empty Frame(Pl & Zero & hp & Ptr & Lim) (Ready & Merge)Which Run.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs s=memaddrs en)by exact(f_equal(@memaddrs _ _)Frame).
assert(Byte:be s=be en)by exact(f_equal(@be _ _)Frame).
assert(K:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals s)k=FLOOKUP(globals en)k).
{ intros k E R;rewrite(f_equal(@globals _ _)Frame:globals s=globals(Ye2 en parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Stack:Ya0 s parent prev).
{ refine(conj Ev(conj Cur(conj(ex_intro _ empty Empty)_))).
destruct Pl as(b & h & cap & fp & top & P).
exists b,h,cap,fp,top;unfold Yj;rewrite Mem,!K by discriminate;exact P. }
assert(Room:Yqx s parent prev)by(left;unfold Yj;rewrite Mem;exact Zero).
destruct Which as[->| ->].
- assert(Hp:Yo s hp)by(unfold Yo;rewrite K by discriminate;exact Ptr).
refine(YesD s v parent prev prev hp Ms Fr Stack Room Hp Lim Low Gap _ Run).
intros a Call;exact(YdTs s a child parent Ms Ch Fc Fr Above(Y6w en s child Mem Dom Byte Ready)Call).
- refine(Ye1o s v parent prev prev Ms Fr Stack Room Low Gap _ Run).
intros a Call;exact(Merge s a(YfYc en s(proj1 M)At)Mem Call).
Qed.
End QaUK.

Module QaTZ.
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
Import QakJ QaTh Qa5L QY Qap Qf7 QOg QdX QwM Qac Qc6J QaUK QaRk QalH Qbr8 QxF QjA QN Qbh.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition deposit_effect {F}(en mid:state 64 F)child parent prev rest bs tx msg fence first:=
YbFy en mid child /\
pop_transfer en mid parent prev rest bs tx msg fence first /\
forall p r,List.In(p,r)rest ->forall b len,Yef mid p b len ->Yef en p b len.

Lemma Yd0O(en mid x:S)child parent prev rest bs tx msg fence first:
YG child ->YG parent ->w2n child+280<=w2n parent ->
deposit_effect en mid child parent prev rest bs tx msg fence first ->
Yl x=Yl(Ye2 mid parent prev) ->
Ya7b en parent ->Yh3 en parent ->YER en parent prev ->
Y37 en parent prev rest bs tx msg fence first ->Yaom en bs tx msg fence first ->
Yh3 x parent /\YER x parent prev /\Ycp x parent prev /\
Yge x parent /\Yj x parent 216=panSem.Word(n2w 0) /\
Y37 x parent prev rest bs tx msg fence first /\YdMC x parent prev rest bs tx msg fence first.
Proof.
intros Fc Fr Gap((High & Keys) & Transfer & Back)Eq((b & sp & cap & fp & top & W) & Z & _)Fit Log Res Roots.
destruct(YfOl en mid parent prev rest bs tx msg fence first Transfer Back Res Roots)as(Rm & Root).
destruct(YheY mid x parent prev rest bs tx msg fence first Eq Rm)as(Rx & Own).
pose proof Transfer as(Full & (D & Grow & Cells & _) & _).
assert(Mem:memory x=memory mid)by exact(f_equal memory Eq).
assert(Keep:forall i,i<=232 ->Yj x parent i=Yj en parent i).
{ intros i I;unfold Yj;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
split;[unfold Yh3,Ybh;rewrite !Keep by lia;exact Fit|split].
- refine(YarV en x parent prev _ Log);intros;apply Keep;lia.
- split.
+ refine(YmX en x parent prev Full(eq_trans(f_equal memaddrs Eq)D)_ _).
* intros l A;destruct(Grow l A)as(h & H & B).
exists h;rewrite(f_equal globals Eq:globals x=globals(Ye2 mid parent prev)).
cbn[Ye2 set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
* intros;rewrite Mem;now apply Cells.
+ refine(conj _(conj(eq_trans(Keep 216 ltac:(lia))Z)(conj Rx(Own Root)))).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Eq:globals x=globals(Ye2 mid parent prev)).
cbn[Ye2 set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
Qed.
End QaTZ.

Module Qbe0.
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
Import QaA QgD Qb9 Qa27 QOg Qgf QlB Qac QP7 QaG QN Qaz QaO Qad Qcd QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition Yaxn {F}(en:state 64 F)bs tx msg fence first:=
exists pl rows n bo arr log builder,Yee en bs pl rows n bo arr tx log builder msg fence first.

Lemma YcC6(en x:S)parent prev bs pl rows n bo arr tx log builder msg fence first:
Yak en bs pl rows n bo arr tx log builder msg fence first ->
Yau en ->w2n(YE bs)+59<=w2n tx ->
Yl x=Yl(Ye2 en parent prev) ->
Yaxn x bs tx msg fence first.
Proof.
intros R Links Gap Eq.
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
exists pl,rows,n,bo,arr,log,builder;split.
- exact(Yu5 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yb8 u x Eq U)Gap).
- split.
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(Yaye x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))).
Qed.
End Qbe0.

Module Qcwm.
Import Qae.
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
Import Qam0 Qb9 QaTh Qa5L QY Qap Qf7 QaE QQ QwM Qcf Qb4G QcLx Qcci QafS QbdF QxF QjA QN Qbh Qai0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import lemmas.
Import extra.

Import ListNotations.

Lemma Yc1Y(x s t:S)ev rec rest r hp:
mapped s ->YG ev ->Ya0 s ev rec ->
Yo s hp ->w2n hp<=scratchStart ->
Yh3 s ev ->YER s ev rec ->Ycp s ev rec ->
Yb6z x s rest ->
(forall p q,List.In(p,q)rest ->forall b len,Yef x p b len ->w2n b+len<=scratchStart) ->
evaluate(YHC,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
YQR x s t ev rest /\forall bs tx msg fence first,Yb1 s t bs tx msg fence first.
Proof.
intros M Fr St Ptr Hi Fit Log Full Old Bound Run Flow.
pose proof St as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(u & z & Mu & G & Du & Bu & Clear & Push & End).
assert(Slots:forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->Yj u ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J;apply YaHa;[exact Fr|lia|cbn in J;lia|cbn in J;lia]. }
assert(Su:Ya0 u ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by tauto;now rewrite G. }
assert(Fu:Yh3 u ev)by(unfold Yh3,Ybh in *;rewrite !Slots by tauto;exact Fit).
assert(Lu:YER u ev rec)by(refine(YarV s u ev rec _ Log);intros;apply Slots;tauto).
assert(Pre:pop_tail s u ev rec).
{ apply(YcvX s u ev rec Du Bu);[intros;now rewrite G|].
intros a A;apply Clear;intros i I;apply(YbMd ev rec a i Fr A);cbn in I;lia. }
pose proof(YcvT x s u ev rec rest hp Fr Full Ptr Hi Old(Ycnb s u ev rec Pre))as Span.
destruct(YgEe x s u z[Var Local(strlit "av")]ev rec rest r Mu Fr Su Fu Lu Full Bound Span Push Flow)
as(Heap & (D & Grow & W & Park) & Pass).
split.
{ intros a A;rewrite(f_equal memory End:memory t=memory z),Heap by lia.
apply(proj1(proj2(proj2 Pre)));left;lia. }
split.
- unfold YQR;rewrite(f_equal memaddrs End:memaddrs t=memaddrs z),
(f_equal globals End:globals t=globals z),(f_equal memory End:memory t=memory z).
exact(conj D(conj Grow(conj W Park))).
- intros bs tx msg fence first.
apply(YeA s z t);[apply(YeA s u z)|].
+ exact(proj2(proj2(proj2 Pre))_ _ _ _ _).
+ apply Pass.
+ exact(Ya1 z t _ _ _ _ _ End).
Qed.
End Qcwm.

Module QbAm.
Import QZ QY.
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
Import Qb9 QGm Qcbt Qbpz Qyl QU QBk QTm QuS Qm5 Qap Qf7 Qm4 QQd QQ QwA QwM Qcwm Qbp3 Qcci QafS QeX QjA QN Qaq QaxV Qai0 Qad Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma Yc11(s c:T)child ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YYm s ev rec ->Ycp s ev rec ->
Ycn s bs tx msg fence first[(ev,rec)] ->Yjs s bs tx msg fence first ev ->
evaluate(Yc0,s)=(None,c) ->
Yj c msg 32=Yj s msg 32 /\YYm c ev rec /\Ycp c ev rec /\
exists hp stop,Yo s hp /\Yo c stop /\w2n hp<=w2n stop<=scratchStart.
Proof.
intros M Fr Gap Ch I Ready Full Chain Space Run.
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
destruct(YabK s c h M Ptr Al Limit Run)as(stop & H & _ & Span).
change(w2n h<=scratchStart)in Limit.
destruct(Yad8 s bs pl rows n bo arr tx log builder msg fence first ev rec Fr Full FM ltac:(lia)Space)
as(Log & Base).
pose proof(Yaxx s c child ev rec bs pl rows n bo arr tx log builder msg fence first[(ev,rec)]
Chain(or_introl eq_refl)Full M Fr Gap Ch I Log Base h old fresh warm L Run)as W.
split.
{ unfold Yj;apply W;left;left;left;left;right;right;left.
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|split;[exact(Yc6n s c ev rec h child M Fr Gap(proj1(proj1 I))Ch Ptr Limit Al Full Run)|exists h,stop;auto]].
refine(Ybv7 s c ev rec Ready(pre_keys Yc0 s c None(proj1 M)ltac:(cbn;tauto)Run)_ _).
- intros i J;apply W;left;left;left;right;exists i;auto.
- apply W;left;left;now right.
Qed.

Lemma YkbD(s t:T)p child ev rec rest r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->w2n child+280<=w2n ev ->Ya s(strlit "child")child ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YYm s ev rec ->Ycp s ev rec ->
Ycn s bs tx msg fence first((ev,rec)::rest) ->Yjs s bs tx msg fence first ev ->
(p=YkE \/p=Yyw) ->
evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yj t msg 32=Yj s msg 32 /\YaQk s t child ev rec rest bs tx msg fence first.
Proof.
intros M Fr Gap Ch I Low Room Ready Full(owns & R & Seg)Space Which Run Flow.
assert(Arms:exists tail,p=Seq Yc0 tail /\(tail=YtA \/tail=YHC)).
{ destruct Which as[->| ->];[exists YtA|exists YHC];split;auto;reflexivity. }
destruct Arms as(tail & -> & Cases).
destruct(YoZ Yc0 tail _ _ _
ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto)
(proj1 M)Run Flow)as(c & Merge & Tail).
assert(Chain:Ycn s bs tx msg fence first[(ev,rec)]).
{ exists owns;split;[exact R|];intros p q[Eq|[]];apply(Seg p q);now left. }
destruct(Yc11 s c child ev rec bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch I Ready Full Chain Space Merge)as(Target & (St & Fit & Log & Zero) & Fc & hp & top & Ptr & H & Span).
assert(Bound:forall p q,List.In(p,q)rest ->forall b len,Yef s p b len ->w2n b+len<=w2n hp).
{ destruct R as(h & _ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
intros p q J b len L;exact(proj2(proj2(Bounds b len(proj1(Seg p q(or_intror J)b len L))))). }
assert(Old:Yb6z s c rest).
{ intros p q J b len L a A;specialize(Bound p q J b len L);unfold YA in A.
exists top;split;[exact H|change(w2n Yy)with scratchStart;lia]. }
assert(Roof:forall p q,List.In(p,q)rest ->forall b len,Yef s p b len ->w2n b+len<=scratchStart)
by(intros p q J b len L;specialize(Bound p q J b len L);lia).
pose proof(YP _ _ _ _ Merge M)as Mc.
assert(Out:(forall a,w2n a+8<=w2n top ->memory t a=memory c a) /\YQR s c t ev rest /\forall bs tx msg fence first,Yb1 c t bs tx msg fence first).
{ destruct Cases as[->| ->].
- exact(Ybv6 s c t YtA ev rec rest r top(or_intror eq_refl)
Mc Fr Low Room St H(proj2 Span)Zero Fit Log Fc Old Roof Tail Flow).
- exact(Yc1Y s c t ev rec rest r top Mc Fr St H(proj2 Span)Fit Log Fc Old Roof Tail Flow). }
destruct Out as(Heap & End & Pass).
split.
{ pose proof R as(h & _ & _ & _ & P & _ & _ & _ & _ & _ & MF & FH & _).
unfold Yo in P;rewrite Ptr in P;injection P as <-.
rewrite <-Target;unfold Yj;apply Heap;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
right;exists s,c,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Merge(conj _(conj End(conj _(Pass _ _ _ _ _)))))))).
- unfold YQR;repeat split;intros;auto.
- intros X RX;exists X;auto.
Qed.
End QbAm.

Module QdF8.
Import Qa3.
Import Qce.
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
Import asm.
Import panLang.
Import QY QU QOw Qjq Qcz Qow QcK QcW Qoj QOg QJ Qac QbA QN.
Open Scope N_scope.


Local Opaque evaluate.


Import alignment.
Local Opaque Yi.


Lemma YcNy {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:
r<>Error ->lreach root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\lreach root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply lrs;[exact At|apply l_dec;assumption]|auto]].
Qed.
 
Theorem YkMd {F} (s t:state 64 F)child rec parent previous msg result :
code s=Yi ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous(n2w 2)msg ->
evaluate(finish_body,s)=(Some result,t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous) ->
exists en mid,lreach finish_body s Yco en /\ Yl en=Yl s /\
Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child /\Ya en(strlit "msg")msg /\
evaluate(Yco,en)=(None,mid) /\
Yj mid rec 8=panSem.Word previous /\
exists u last,reached finish_body s YdO u /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child /\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")msg /\
Yl u=Yl(Ye2 mid parent previous) /\
evaluate(YdO,u)=(Some result,last) /\ Yl last=Yl t /\
Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56).
Proof.
intros Code Flow Rec Child(Parent & Prev & Kind & Msg)E Out.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
pose proof(Qa3.lr0 finish_body s)as Path.
destruct(YcNy _ _ _ _ _ _ _ _ _ OK Path E)as(r & z & R & Step & Body & M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(YcNy _ _ _ _ _ _ _ _ _ OK Path Body)as(c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac read_saved_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YcNy _ _ _ _ _ _ _ _ _ ok site E)as(val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
read_saved_binding rec Body' 0 P0 Path OK. read_saved_binding rec Body' 16 Kind Path OK. read_saved_binding rec Body' 40 Msg Path OK.
destruct(YcNy _ _ _ _ _ _ _ _ _ OK Path Body')as(refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
read_saved_binding rec Body' 48(Ybo s rec 48)Path OK.
read_saved_binding rec Body' 56(Ybo s rec 56)Path OK.
read_saved_binding rec Body' 72(Ybo s rec 72)Path OK.
read_saved_binding rec Body' 80(Ybo s rec 80)Path OK.
do 1(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YcNy _ _ _ _ _ _ _ _ _ OK Path Body')as(val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind") (n2w 2) /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
assert(Site:lreach finish_body s Yco entry)by(exact(lrs _ _ _ _ _ _ Path(l_seql _ _ _))).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_)=_=>change q with Yco in Body' end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate in Body'.
destruct(evaluate(Yco,entry))as[[r|]mid]eqn:Pre.
{ injection Body' as Eq _;subst r;exfalso.
destruct Flow as[(v & ->)|(v & ->)].
- exact(Ybhx _ creation_prefix_returns _ _ _ Pre).
- exact(Yelz entry mid v Code Pre). }
exists entry,mid;refine(conj Site(conj eq_refl(conj K(conj Ch(conj M(conj Pre _)))))).

pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ Path) (seq_right_run _ _ _ _ Pre))as Visit.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylc(strlit "rec")Yco eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact P).
rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbPJ _ _ _ rest mid _ _ OK After)as(u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite Pm in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbPJ _ _ _ rest ps _ _ OK Next)as(d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].

destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?last)=>
pose proof(proj2(YaNS ds last _(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Code)Dispatch))as G;
assert(DoneFrame:Yl t=Yl last)by congruence;pose proof(f_equal(@globals 64 _)DoneFrame:globals t=globals last)as DoneG;
rewrite DoneG,G in Out end.
cbn[set_kvar set_global set_globals globals]in Out;rewrite FLOOKUP_UPDATE in Out.
change(Some v=Some(ValWord previous))in Out;injection Out as ->.
split.
{ lazymatch type of Read with eval ?ps _=_=>
exact(Ym5 _ _ _ _(QU.Ybc ps _ _(n2w 8)Rm)Read)end. }
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
all:unfold Ya;cbn[set_kvar set_global set_globals locals];
lazymatch goal with |- FLOOKUP _ ?key = _ =>
rewrite(Ylc key Yco eq_refl _ _ _ Pre I)end;
unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdF8.

Module QalV.
Import Qa3.
Import QbA QalU.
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
Import QdF8 QY QU QRN Qjq Qcz Qow QcW QaE QQ QOg Qab QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yc13 {F}(en s:state 64 F)child rec parent prev(kind:word 64)message:=
(kind<>n2w 2 /\Yl s=Yl(Ye2 en parent prev) /\
Ya s(strlit "out_start")(Y8(memory en)rec 72) /\
Ya s(strlit "out_size")(Y8(memory en)rec 80)) \/
(kind=n2w 2 /\exists sn mid,
lreach Qcz.finish_body en Yco sn /\Yl sn=Yl en /\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child /\Ya sn(strlit "msg")message /\
evaluate(Yco,sn)=(None,mid) /\Yj mid rec 8=panSem.Word prev /\
Yl s=Yl(Ye2 mid parent prev)).

Lemma Yb6B(x s:S)parent prev empty:
Yl s=Yl(Ye2 x parent prev) ->
FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty).
Proof.
intros E H;rewrite(f_equal globals E:globals s=globals(Ye2 x parent prev)).
cbn[Ye2 set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H.
Qed.

Lemma Yc12(en z:S)child rec parent prev kind message result empty:
mapped en ->YD en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
Yiq en rec parent prev kind message ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
exists s last,reached Qcz.finish_body en YdO s /\
YD s parent /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\
Ya s(strlit "child")child /\Ya s(strlit "kind")kind /\Ya s(strlit "msg")message /\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\
Yc13 en s child rec parent prev kind message /\
evaluate(YdO,s)=(Some result,last) /\Yl last=Yl z.
Proof.
intros M A R Empty Link Flow Run Keep.
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YkMd en z child rec parent prev message result(proj1 M)Flow R A Link Run Keep)
as(sn & mid & Path & Eq & K & Ch & Msg & Body & Slot & s & last & At & Ev & Cur & C & Kind & Name & Frame & Call & End & _).
exists s,last;refine(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj _(conj _(conj Call End))))))))).
+ apply(Yb6B mid s parent prev empty Frame).
rewrite(YihN sn mid None(proj1(path_mapped _ _ _ _ M(Yac _ _ _ _ Path)))Body).
now rewrite(f_equal globals Eq:globals sn=globals en).
+ right;split;[reflexivity|exists sn,mid;auto 10].
- assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result OK R A Link NC Run)
as(s & last & At & Ev & Cur & C & Kind & Name & Frame & Call & End & _ & _ & _ & _ & Off & Size & _).
exists s,last;exact(conj At(conj Ev(conj Cur(conj C(conj Kind(conj Name(conj
(Yb6B en s parent prev empty Frame Empty)(conj(or_introl(conj NC(conj Frame(conj Off Size))))(conj Call End))))))))).
Qed.
End QalV.

Module QbHv.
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
Import Qkh Qb9 Qa27 QCq QY QBm QOg QqM Qac QafS QaS QjA QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma Ylsd(en x v:T)child parent prev rest bs tx msg fence first:
Yl x=Yl(Ye2 en parent prev) ->
YaQk x v child parent prev rest bs tx msg fence first ->
YaQk en v child parent prev rest bs tx msg fence first.
Proof.
intros Frame Paths.
assert(Mem:memory x=memory en)by exact(f_equal memory Frame).
assert(Dom:memaddrs x=memaddrs en)by exact(f_equal memaddrs Frame).
assert(Hp:forall low,YaG low(globals en) ->YaG low(globals x)).
{ intros low(h & Ptr & Bound);exists h;split;[|exact Bound].
rewrite(f_equal globals Frame:globals x=globals(Ye2 en parent prev)).
cbn[Ye2 set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact Ptr. }
assert(Region:forall t,YeG x t bs tx msg fence first ->YeG en t bs tx msg fence first).
{ intros t Pass owns Rt;apply Pass.
apply(Ya1 _ _ bs tx msg fence first Frame).
exact(proj1(YayS en parent prev bs tx msg fence first)owns Rt). }
assert(Rel:forall p b len,Yef en p b len ->Yef x p b len).
{ unfold Yef,Yj;now rewrite Mem. }
assert(Span:forall u,YQR x x u parent rest ->YQR en en u parent rest).
{ intros u(D & Grow & Words & Park).
refine(conj(eq_trans D Dom)(conj(fun l A=>Grow l(Hp l A))(conj _ _))).
- intros q Q;rewrite <-Mem;apply Words.
unfold YdW,Yxm,YOS,Yj;now rewrite Mem.
- intros p r I b len L q Q;rewrite <-Mem;exact(Park p r I b len(Rel p b len L)q Q). }
destruct Paths as[(H & R)|(u & z & pl & rows & n & bo & arr & log & builder & M & C & Idx & Run & H & (D & G & W & P) & R & Pass)].
- left;exact(conj(Span v H)(Region v R)).
- right;exists u,z,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj C(conj Idx(conj Run(conj(Span u H)(conj _(conj(Region u R)Pass))))))).
exact(conj D(conj G(conj W(fun p r I b len L=>P p r I b len(Rel p b len L))))).
Qed.
End QbHv.

Module Qbxs.
Import QaTZ.
Import Qbe0.
Import QaRk.
Import Qbh.
Import QaTh Qa5L.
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
Import QOF Qkh QGm QmL Qcj QY QU QTm Qap Qf7 QaE QQ QOg QwA Qgf QdX Qqk Qac Qbp3 QaUK QalH QbAm Qbr8 QafS QalV QbHv QxF QeX QjA QaR QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition Ykbd {F}(en x:state 64 F) (kind:word 64) (p:prog 64)
child parent prev(rest:list(word 64*word 64))bs tx msg fence first:=
kind=n2w 2 ->exists mid,Yl x=Yl(Ye2 mid parent prev) /\
Yj mid msg 32=Yj en msg 32 /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=Yji /\Ypb mid child /\Ybf mid child msg) \/
((p=YkE \/p=Yyw) /\Yaxn x bs tx msg fence first)).

Lemma Yk5d(en s x v:S)child rec parent prev rest bs tx msg fence first kind message empty p o:
mapped x ->YG child ->YG parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yc13 en s child rec parent prev kind message ->Yl x=Yl s ->
Ya x(strlit "child")child ->Ya7b en parent ->Ybhl en child parent ->
(p=Yji \/p=YkE \/p=Yyw) ->
evaluate(p,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Yh3 en parent ->YER en parent prev ->Ycp en parent prev ->
Y37 en parent prev rest bs tx msg fence first ->Yaom en bs tx msg fence first ->
Ybf en child msg ->
(forall u:S,Yl u=Yl(Ye2 en parent prev) ->Yaxn u bs tx msg fence first) ->
Ykbd en x kind p child parent prev rest bs tx msg fence first ->
Yj v msg 32=Yj en msg 32 /\YaQk en v child parent prev rest bs tx msg fence first.
Proof.
intros M Fc Fr Gap Low Room Ev Cur E Switch Eq Ch Out Support Which Run Flow
Fit0 Log0 Full0 Resources Roots Child0 Handles0 Create.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(Middle:exists mid,Yl x=Yl(Ye2 mid parent prev) /\
Yj mid msg 32=Yj en msg 32 /\
deposit_effect en mid child parent prev rest bs tx msg fence first /\
((p=Yji /\Ypb mid child /\Ybf mid child msg) \/
((p=YkE \/p=Yyw) /\Yaxn x bs tx msg fence first))).
{ destruct Switch as[(_ & A & _)|(K & _)];[|exact(Create K)].
exists en;split;[exact(eq_trans Eq A)|split;[reflexivity|]].
split.
- split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+ split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+ split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- destruct Which as[F|Gd];[left;exact(conj F(conj(proj1 Support)Child0))|right;exact(conj Gd(Handles0 x(eq_trans Eq A)))]. }
destruct Middle as(mid & Sw & Target & Effect & Arms).
destruct(Yd0O en mid x child parent prev rest bs tx msg fence first Fc Fr Gap Effect Sw
Out Fit0 Log0 Resources Roots)as(Fit & Log & Full & Pl & Zero & (Chain & Space) & Owned).
assert(Ready:YYm x parent prev).
{ refine(conj _(conj Fit(conj Log Zero)));unfold YD in Ev.
refine(conj _(conj _(conj(ex_intro _ empty _)Pl)));unfold YD;now rewrite G. }
assert(Body:Yj v msg 32=Yj x msg 32 /\YaQk x v child parent prev rest bs tx msg fence first).
{ destruct Arms as[(Bad & R & L)|(Good & Success)].
- pose proof(Ym7 mid x child msg(f_equal memory Sw)L)as Links.
pose proof(Y6w mid x child(f_equal memory Sw)(f_equal memaddrs Sw)(f_equal be Sw)R)as Rdy.
pose proof Owned as(_ & (hp & _ & _ & _ & Ptr & _ & Hi & _) & _).
subst p;exact(YiIP x v child parent prev rest o hp bs tx msg fence first
M Fr Low Room Ptr Hi Ready Full Ch Fc Rdy Links Owned Run Flow).
- destruct Success as(pl & rows & n & bo & arr & log & builder & H).
exact(YkbD x v p child parent prev rest o bs pl rows n bo arr tx log builder msg fence first
M Fr Gap Ch(conj(proj1 Ready)H)Low Room Ready Full Chain Space Good Run Flow). }
destruct Body as(Final & Body).
split;[rewrite Final,<-Target;unfold Yj;now rewrite(f_equal memory Sw:memory x=memory mid)|].
exact(Yhjy en mid v child parent prev rest bs tx msg fence first(proj1(proj2 Effect))
(Ylsd mid x v child parent prev rest bs tx msg fence first Sw Body)).
Qed.
End Qbxs.

Module QdF9.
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
Import Qa2 QuS QZ Qap QbV Qbw QaE QQ QJ QbdF Qov QN QQ9 QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)Yxv=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)Yxv=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YkFT(s t:S)ev rec r:
mapped s ->YG ev ->YD s ev ->
evaluate(YiF,s)=(r,t) ->pop_tail s t ev rec.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
refine(YcvX s t ev rec Dom Be _ _).
- intros k I;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ I)s t _(proj1 M)Run).
- intros a A;apply HK;destruct A as[H|[H|[->| ->]]];try rewrite Off by lia;lia.
Qed.

Lemma Yiaj(s t:S)ev rec:
mapped s ->w2n rec+104<=w2n ev ->Ywl s scratchStart(w2n rec) ->
evaluate(YrJ,s)=(None,t) ->YG ev ->pop_tail s t ev rec.
Proof.
intros M Gap Range Run(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
refine(YcvX s t ev rec Dom Be _ _).
- intros k I;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)s t _(proj1 M)Run).
- assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
intros a A;apply(Yao7 s t scratchStart(w2n rec)(proj1 M)End Range Run).
destruct A as[H|[H|[->| ->]]];try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdF9.

Module QbHw.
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
Import QbYB QY Qyl Qah QU QTm Qce Qcz Qow QuS Qm5 Qap QaE QJ8 QQ QwA Qqk QJ Qac Qbr7 QdF9 QbdF QN QyE QQ9 QcE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YdMy(en s last:S)result parent prev kind child empty:
mapped s ->YD s parent ->
Ya s(strlit "kind")kind ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
reached Qcz.finish_body en YdO s ->
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(kind<>n2w 2 ->forall p v,(p=Yji \/p=YkE) ->
evaluate(p,s)=(None,v) ->Ywl v scratchStart(w2n prev)) ->
exists p x v o,Yl x=Yl s /\Ya x(strlit "child")child /\
((kind=n2w 2 /\((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw))) \/
(kind<>n2w 2 /\x=s /\(p=Yji \/p=YkE))) /\
reached Qcz.finish_body en p x /\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
pop_tail v last parent prev.
Proof.
intros M A K Child Empty At Fr Low Gap Result Dispatch Range.
assert(Split:exists t r,evaluate(YiG,s)=(r,t) /\
((r=None /\evaluate(YiF,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq YiG YiF,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)t last exn(proj1(YP _ _ _ _ Pref M))Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }

assert(Tail:pop_tail t last parent prev).
{ destruct Cases as[(-> & Release & _)|(_ & -> & _)].
- assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
exact(YkFT t last parent prev _(YP _ _ _ _ Prefix M)Fr Ev Release).
- exact(YboQ last last parent prev Fr Low Gap(YbMc last last parent prev eq_refl)). }
destruct(classical_dec(kind=n2w 2))as[->|NC].
- destruct(YbES Qcz.finish_body en s t child empty r At K Child Empty Run Flow)
as(p & v & C & CasesP & Site & Arm & Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj(or_introl(conj eq_refl CasesP))(conj Site(conj Arm(conj Flow _)))))).
exact(YbMf v t last parent prev(YboQ v t parent prev Fr Low Gap(YbMc v t parent prev Frame))Tail).
- specialize(Range NC).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=Yji \/p=YkE) /\reached Qcz.finish_body en p s /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yji;split;[now left|];split;assumption.
- exists YkE;split;[now right|];split;assumption. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
+ injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p & Which & Site & Arm).

exists p,s,u,(Some q);refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj Flow _)))))).
exact(Tail).
+ destruct(Transfer u None Pick(or_introl eq_refl))as(p & Which & Site & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
exists p,s,u,None;refine(conj eq_refl(conj Child(conj(or_intror(conj NC(conj eq_refl Which)))(conj Site(conj Arm(conj(or_introl eq_refl)_)))))).
exact(YbMf u t last parent prev(Yiaj u t parent prev(YP _ _ _ _ Pick M)Gap(Range p u Which Arm)Run Fr)Tail).
Qed.
End QbHw.

Module Qbr9.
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
Import Qpa QdA QY Qah QU Qce QZ Qap Qcc QaE Qoj QaL QQ QOg QwA Qqk Qac QbA Q2N QN QQ9 Qbh Qet QIK Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example arms_keep_ev:keeps_key(strlit "ev")Yme Yji=true /\keeps_key(strlit "ev")Yme YkE=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition Yb5k {F}(en:state 64 F)parent prev rec:=
buffer_below_rec en parent prev /\
(Y8(memory en)rec 80=n2w 0 \/
w2n(Y8(memory en)rec 72)+w2n(Y8(memory en)rec 80)<=w2n(Y8(memory en)parent 32)).

Lemma YdJD {F}(start x en:state 64 F)child rec parent prev rest:
YbL start x ->YaK x child rec((parent,prev)::rest) ->
holds(suspended_output parent rec)(memory x) ->scratchStart<=w2n rec ->
YG parent ->YjD x en ->Yb5k en parent prev rec.
Proof.
intros(c & r & fs & root & stack & Ex & Nested & Chain & _ & _ & _ & upper & Ptr & Buffers)
(A & B & Ch) (_ & _ & Window)Low Fr(High & _).
pose proof(proj1 Ex)as(E & R & _).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Chain _ Ch)as Eq;injection Eq as ->.
destruct(Yc1i _ _ _ _ _ _ _ Buffers)as(Lo & Size & Fit & Top & _).
destruct Ex as((_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & _ & P & _ & Le & End) & _).
rewrite P in Ptr;injection Ptr as <-.
inversion Nested as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Fr as(Floor & Roof & _).
change scratchEnd with 2965299200 in Roof.
destruct Fc as(_ & ChildEnd & _);change scratchEnd with 2965299200 in ChildEnd.
change(w2n Yy)with scratchStart in High.
assert(Keep:forall p i,(p=parent \/p=rec) ->i<=80 ->
Y8(memory en)p i=Y8(memory x)p i).
{ intros p i H I;unfold Y8;rewrite High;[reflexivity|].
destruct H as[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yb5k,buffer_below_rec;rewrite !Keep by(auto || lia);split;[lia|exact Window].
Qed.

Lemma YdJB {F}(en s v:state 64 F)parent prev rec p:
mapped s ->YG parent ->YD s parent ->
Yb5k en parent prev rec ->Yl s=Yl(Ye2 en parent prev) ->
Ya s(strlit "out_start")(Y8(memory en)rec 72) ->
Ya s(strlit "out_size")(Y8(memory en)rec 80) ->
(p=Yji \/p=YkE) ->evaluate(p,s)=(None,v) ->
(forall i,Ymm i ->Yj v parent i=Yj s parent i) ->
Ywl v scratchStart(w2n prev).
Proof.
intros M Fr Act(Below & Window)Eq Off Size Which Arm Bv.
assert(Mem:memory s=memory en)by exact(f_equal(@memory _ _)Eq).
assert(Fields:forall i,Ymm i ->Yj v parent i=Yj en parent i)
by(intros i I;rewrite(Bv i I);unfold Yj;now rewrite Mem).
pose proof(YP _ _ _ _ Arm M)as Mv.
assert(Ev:YD v parent).
{ unfold YD in *;rewrite<-Act.
destruct Which as[->| ->];[exact(Yao _ _(proj1 active_writer_table)(Yji,s)(proj1 M)(proj1 arms_keep_ev)None v Arm)
|exact(Yao _ _(proj1 active_writer_table)(YkE,s)(proj1 M)(proj2 arms_keep_ev)None v Arm)]. }
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key Keys;refine(Ylc key p _ s v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
apply(YcHI v parent prev(Y8(memory en)rec 80) (Y8(memory en)rec 72)Mv Fr Ev(YhPY en v parent prev Fields Below)).
+ unfold Ya;rewrite Words by auto;exact Size.
+ unfold Ya;rewrite Words by auto;exact Off.

+ destruct Window as[Z|Fit];[now left|right;right].
unfold Y8;unfold Yj in Fields;rewrite Fields by(unfold Ymm;auto);exact Fit.
Qed.
End Qbr9.

Module Qbp4.
Import Qa3.
Import QakJ QaeU QjA Qaq Qkh QcC.
Import QaTZ QmL Qjq.
Import Qbe0 Qcj QOg.
Import QaRk.
Import QxF QaTh Qf7.
Import Qbxs.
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
Import QzZ QY QU QTm Qcz Qow QcW Qap Qcc QaE QQ QwA Qqk Qab QJ Qac Qbr7 QbHw QaUK Qbr9 QafS QalV QbdF QN QQ9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YcvS {F}(en z:state 64 F)child rec parent prev rest bs tx msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
Yiq en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
Yj mid msg 32=Yj en msg 32 /\
(YbFy en mid child /\
YeG en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef en p b len ->
forall a,YA b len a ->memory mid a=memory en a)) /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Ybf mid child msg) /\
(Yj mid child 160=panSem.Word(n2w 0) ->Yau mid).

Lemma Ykbb(en z:S)child rec parent prev rest bs tx msg fence first result empty:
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
(forall u:S,Yl u=Yl(Ye2 en parent prev) ->Yaxn u bs tx msg fence first) ->
(forall p r,List.In(p,r)((parent,prev)::rest) ->
YG p /\w2n child+280<=w2n r /\Ycp en p r) ->
(forall mid: S,YeG en mid bs tx msg fence first ->Yau mid ->
forall u:S,Yl u=Yl(Ye2 mid parent prev) ->Yaxn u bs tx msg fence first) ->
(forall sn mid,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->evaluate(Yco,sn)=(None,mid) ->Ypb mid child) ->
Yb5k en parent prev rec ->
YcvS en z child rec parent prev rest bs tx msg fence first ->
exists v,(Yj v msg 32=Yj en msg 32 /\YaQk en v child parent prev rest bs tx msg fence first) /\pop_tail v z parent prev.
Proof.
intros M Chain Empty Fr Low Gap Flow Run Prev Fc Above ParentOut Support Fit Log Full Resources Roots Child0 Handles0 Pack Lookup Restore Output Sites.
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
exists v;split.
{ exact(Yk5d en s x v child rec parent prev rest bs tx msg fence first kind message empty p o
(path_mapped _ _ _ _ M Path)Fc Fr Above Low Gap Ev Cur E Switch Eq C ParentOut Support Which Body Out Fit Log Full Resources Roots Child0 Handles0
ltac:(intro Two;subst kind;
destruct Switch as[(Ne & _)|(_ & sn & mid & Path0 & F & K0 & Ch0 & Msg0 & Pre & Saved & Sw)];
[exact(False_rect _(Ne eq_refl))|];
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path0 F K0 Ch0 Msg0 Pre Saved)
as(Target & (High & Pass & Park) & Fail & Success);
destruct(YaAM en sn mid M F Pre)as(Dom & Grow);
pose proof(conj High(YbFz en mid child parent prev rest bs tx msg fence first Pack High Dom Grow Pass Park))as Effect;
exists mid;split;[exact(eq_trans Eq Sw)|split;[exact Target|split;[exact Effect|]]];
assert(E160:Yj s child 160=Yj mid child 160)by(unfold Yj;now rewrite(f_equal memory Sw:memory s=memory mid));
destruct CaseP as[(_ & [(NZ & Bad)|(Zero & Good)])|(Ne & _)];
[left;split;[exact Bad|split;[exact(Restore sn mid Path0 F Pre)|apply Fail;now rewrite <-E160]]
|right;split;[now right|apply(Lookup mid Pass);[apply Success;now rewrite <-E160|exact(eq_trans Eq Sw)]]
|exact(False_rect _(Ne eq_refl))])). }
exact(YbMf v last z parent prev Tail
(YboQ last z parent prev Fr Low Gap(YbMc last z parent prev(eq_sym End)))).
Qed.
End Qbp4.

Module QaPu.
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
Import QaFi Q45 Q6g Qcj QY QZ Qap QAv QmP QaR QN Qaq Qad QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma Yahl(s t:T)child bs tx msg fence first owns:
YG child ->YLC s t child ->
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns /\
(forall b len,owns b len ->forall a,YA b len a ->memory t a=memory s a) /\
(Yau s ->Yau t) /\
(Ybf s child msg ->Ybf t child msg).
Proof.
intros Fc Change R.
pose proof Change as(G & D & B & Outside).
pose proof(Y6p _ _ _ Fc Change)as W.
pose proof R as(h & _ & _ & _ & H & Al & Max & _ & _ & _ & Msg & Top & _ & _ & _ & _ & _ & _ & _ & Fit).
split;[exact(Yiz s t bs tx msg fence first owns R D B ltac:(intros;now rewrite G)W)|].
change(w2n h<=scratchStart)in Max.
split.
- intros b len O a(_ & End);destruct(Fit _ _ O)as(_ & _ & Bound);apply W;lia.
- split.
+ refine(YsY s t bs tx msg fence first owns h h R _).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|intros;apply W;lia].
+ assert(Safe:YaDA s t child)by(split;[intros a _ Out;exact(Outside a Out)|intros;now rewrite G]).
refine(Y6o s t child child Safe Fc(or_introl eq_refl)msg _).
intros i I;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QaPu.

Module QbgM.
Import Qa8l Qcj.
Import Qak QY QaH7 QaE.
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
Import QgD QalQ QasL Qb9 Qpa Qas Qep QU QdI QQO QaWO Qv2 Qap Qcc Qj8 QQ Qxg Qac Qabi Qmz QalH QafS QjA Qi8 QN Qad QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YbMe(e last:T):
witer journal_guard journal_body e last ->
last=e \/exists snap count,Ya e(strlit "snap")snap /\
FLOOKUP(globals e)journal_key=Some(ValWord count) /\w2n snap<w2n count.
Proof.
induction 1 as[|w v r u Path IH Guard Nonzero Tick Body Flow];[now left|].
right;destruct IH as[->|Done];[exact(Yaj1 e v Guard Nonzero)|exact Done].
Qed.

Theorem Ybv5(start x mid ep en:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped x ->YaK x child rec((parent,prev)::rest) ->
Yt4 start x ->Yrv x bs tx msg fence first ->
YG parent ->scratchStart<=w2n prev ->
(forall p r,List.In(p,r)rest ->YG p) ->
Yau x ->YbH bs tx log bo arr floor ->
Yl mid=Yl x ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
Yl en=Yl ep ->
(forall snap count,Yj x child 160<>panSem.Word(n2w 0) ->
Yj x rec 24=panSem.Word snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef x p b len ->
YEC x tx log b len)) ->
Yj en msg 32=Yj x msg 32 /\Yau en /\
Yb1 x en bs tx msg fence first /\
(YG child ->Ybf x child msg ->Ybf en child msg) /\
YjD x en /\
pop_transfer x en parent prev rest bs tx msg fence first.
Proof.
intros M C Full Own Fr Low Older Links Bounds Mid Call End Seed.
assert(Frame:Yl en=Yl x ->Yj en msg 32=Yj x msg 32 /\Yau en /\
Yb1 x en bs tx msg fence first /\
(YG child ->Ybf x child msg ->Ybf en child msg) /\
YjD x en /\
pop_transfer x en parent prev rest bs tx msg fence first).
{ intro Eq;split;[unfold Yj;now rewrite(f_equal memory Eq:memory en=memory x)|].
split;[exact(Yb8 x en Eq Links)|].
split;[exact(Ya1 x en _ _ _ _ _ Eq)|].
split;[intros _;exact(Ym7 x en child msg(f_equal memory Eq))|].
split;[exact(Ymc x en Eq)|].
destruct(proj2 Full _ _ _ C)as((_ & _ & (_ & Packets & _) & _) & _).
refine(YgD3 x en parent prev rest bs tx msg fence first Fr Low
(Packets parent prev(or_introl eq_refl)) (fun p r I=>Packets p r(or_intror I))Older
(Ymc x en Eq)(Ya1 x en _ _ _ _ _ Eq)_).
intros p r Old b len Part q Cell;now rewrite(f_equal memory Eq:memory en=memory x). }
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Mid).
destruct(classical_dec(Yj x child 160=panSem.Word(n2w 0)))as[Success|FailFlag].
{ assert(Act:YD mid child)by(unfold YD;rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1 C)).
assert(Flag:Yj mid child 160=panSem.Word(n2w 0))by(unfold Yj;rewrite(f_equal memory Mid:memory mid=memory x);exact Success).
apply Frame;rewrite End,(YbLR mid ep child(proj1 Mm)Act Flag Call);exact Mid. }
destruct(Y7I mid ep(proj1 Mm)Call)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
- apply Frame;now rewrite End,Eq,Mid.
- assert(Xe:Yl e=Yl x)by(now rewrite Fe,Mid).
assert(Ye:Yl en=Yl last)by(now rewrite End,Fl).
destruct(YbMe e last W)as[Eq|(snap & count & S & N & Lt)].
+ apply Frame;now rewrite Ye,Eq,Xe.
+ unfold Ya in Snap,S;rewrite Snap in S;injection S as <-.
change(eval mid YaRc=Some(ValWord sw))in Arg.
rewrite(f_equal globals Xe:globals e=globals x)in N.
assert(Cur:FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec))
by(rewrite(f_equal globals Mid:globals mid=globals x);exact(proj1(proj2 C))).
pose proof(Ym5 _ _ _ _(Ydy mid _ rec 24 Cur)Arg)as Slot.
rewrite(f_equal memory Mid:memory mid=memory x)in Slot.
destruct(Seed sw count FailFlag Slot N Lt)as((address & Live) & Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Xe Links)Bounds
(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)W)
as(_ & LastLinks & High & Move & Groups).
split.
{ rewrite <-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj en msg 32=Yj last msg 32).
exact(Ycqj e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first
(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)Groups 32 ltac:(lia)). }
split;[exact(Yb8 last en Ye LastLinks)|].
split;[exact(YeA x e en _ _ _ _ _(Ya1 x e _ _ _ _ _ Xe)
(YeA e last en _ _ _ _ _ Move(Ya1 last en _ _ _ _ _ Ye)))|].
split.
{ intros Fc L;apply(Ym7 last en child msg(f_equal memory Ye)).
exact(Ycqi e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)High Groups Fc
(Ym7 x e child msg(f_equal memory Xe)L)). }
split;[exact(Yn3 x e en(Ymc x e Xe)(Yn3 e last en High(Ymc last en Ye)))|].
refine(Ykbn start x en child rec parent prev rest bs tx msg fence first log C Full Own Fr Low Older
(Yn3 x e en(Ymc x e Xe)(Yn3 e last en High(Ymc last en Ye)))
(YeA x e en _ _ _ _ _(Ya1 x e _ _ _ _ _ Xe)
(YeA e last en _ _ _ _ _ Move(Ya1 last en _ _ _ _ _ Ye)))_ _).
* apply(Yaba x last en log Ye).
intros b len extra Lo Size Fit Gr.
assert(Bound:forall h,Yo e h ->w2n b+len<=w2n h).
{ intros h P;apply Fit;unfold Yo in P;now rewrite(f_equal globals Xe:globals e=globals x)in P. }
destruct(Groups b len extra Lo Size Bound(QalQ.Ybr9 x e _ _ _ _ Xe Gr))as(G & Keep).
split;[exact G|intros q Q;rewrite(Keep q Q);now rewrite(f_equal memory Xe:memory e=memory x)].
* intros p r Old b len Part.
destruct Live as(rn & prior & L & R).
destruct Own as(owns & Rt & Seg).
exact(YaSg x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False) (ex_intro _ rn(ex_intro _ L R))Rt
(Seg child rec _ C p r(or_intror Old)b len(or_introl Part)) (Sep p r Old b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad)).
Qed.
End QbgM.

Module Qcwn.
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
Import QgD QaHy QalQ QasL Qb9 Qpa Qa1b Qas Qcj QY QU QdI Qjq Qv2 QuV Qap Qj8 QQ Qac Qabi QbgM Qa8l QeX QjA Qi8 QN Qad QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import QaR Qaq.
Lemma YgSY(origin x e last y:T)bs pl rows n bo arr tx log buf address msg fence first(frames:list(word 64*word 64)):
Yl e=Yl x ->Yl y=Yl last ->
Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first ->
(exists owns,YZ x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->owns b len) ->
YHF e last log ->
(forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->YEC x tx log b len) ->
forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->
forall q,YA b len q ->memory y q=memory x q.
Proof.
intros Xe Ye Live(owns & R & Seg)Groups Sep p r I b len Part.
pose proof(Seg p r I b len Part)as O.
destruct(YdTr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior & L).
pose proof(YaSg x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False)L R O(Sep p r I b len Part)
(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit b len O)as(Base & Size & Roof).
assert(Bound:forall hp,Yo e hp ->w2n b+len<=w2n hp).
{ intros hp H;unfold Yo in H;rewrite(f_equal globals Xe:globals e=globals x),Ptr in H;injection H as <-;exact Roof. }
intros q Cell.
rewrite(f_equal memory Ye:memory y=memory last).
rewrite(proj2(Groups b len _ Base Size Bound(QalQ.Ybr9 x e _ _ _ _ Xe G))q Cell).
now rewrite(f_equal memory Xe:memory e=memory x).
Qed.

Lemma YfOk(origin x y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):
mapped x ->YG child ->Yau x ->
YbH bs tx log bo arr floor ->
Ybf x child msg -> (exists owns,YZ x bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->owns b len) ->
(exists e last,Yl e=Yl x /\witer journal_guard journal_body e last /\Yl y=Yl last) ->
(forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->
Yl y=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->YEC x tx log b len) ->
Yj y msg 32=Yj x msg 32 /\YjD x y /\Yb1 x y bs tx msg fence first /\
Ybf y child msg /\(forall p r,List.In(p,r)frames ->forall b len,Yef origin p b len ->forall q,YA b len q ->memory y q=memory x q).
Proof.
intros M Fc Links Bounds Ch Res(e & last & Xe & W & Ye)Seed.
destruct(YbMe e last W)as[Same|(snap & count & S & N & Lt)].
- assert(F:Yl y=Yl x)by(now rewrite Ye,Same,Xe).
split;[unfold Yj;now rewrite(f_equal memory F:memory y=memory x)|].
refine(conj(Ymc x y F)(conj(Ya1 x y _ _ _ _ _ F)
(conj(Ym7 x y child msg(f_equal memory F)Ch)_))).
intros p r Old b len Part q Cell;now rewrite(f_equal memory F:memory y=memory x).
- rewrite(f_equal globals Xe:globals e=globals x)in N.
destruct(Seed e last snap count Xe W Ye S N Lt)as((address & Live) & Sep).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Xe).
pose proof(Y6v x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YJ2 e last bs pl rows n bo arr tx log buf address msg fence first floor
Me(Yb8 x e Xe Links)Bounds Le W)as(_ & _ & High & Move & Groups).
split.
{ rewrite <-(f_equal(fun a=>Yj a msg 32)Xe:Yj e msg 32=Yj x msg 32).
rewrite(f_equal(fun a=>Yj a msg 32)Ye:Yj y msg 32=Yj last msg 32).
exact(Ycqj e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first Le Groups 32 ltac:(lia)). }
split;[exact(Yn3 x e y(Ymc x e Xe)(Yn3 e last y High(Ymc last y Ye)))|].
split;[exact(YeA x e y _ _ _ _ _(Ya1 x e _ _ _ _ _ Xe)
(YeA e last y _ _ _ _ _ Move(Ya1 last y _ _ _ _ _ Ye)))|].
split.
+ apply(Ym7 last y child msg(f_equal memory Ye)).
exact(Ycqi e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child
Le High Groups Fc(Ym7 x e child msg(f_equal memory Xe)Ch)).
+ exact(YgSY origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.

Lemma YiIL(x sn y:T)child bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):
mapped x ->YG child ->Yau x ->
YbH bs tx log bo arr floor ->
Ybf x child msg ->Ycn x bs tx msg fence first frames ->
Yl sn=Yl x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Yco,sn)=(None,y) ->
(forall e last snap count,Yl e=Yl x ->witer journal_guard journal_body e last ->
Yl y=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yef x p b len ->YEC x tx log b len) ->
Yj y msg 32=Yj x msg 32 /\YjD x y /\Yb1 x y bs tx msg fence first /\
Ybf y child msg /\(forall p r,List.In(p,r)frames ->YaJb x y p).
Proof.
intros M Fc Links Bounds Ch Res Eq K C NZ Run Seed.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Err:Yj sn child 160<>panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YaNQ sn y child Ms K C Err Run)as(e & last & Fe & W & Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct Res as(owns & R & Seg).
exact(YfOk x x y child bs pl rows n bo arr tx log buf msg fence first floor frames
M Fc Links Bounds Ch
(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye))))Seed).
Qed.
End Qcwn.

Module Qc6K.
Import Qae.
Import QZ QaFi.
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
Import QaFi Q2r QasL Q45 Q6g Qb9 Qa1b Qas Qcj QY QT QU QOw QdI Q7q QAU QTF Qv2 Qap QaE Qoj Qj8 QQ Qac QakJ QaPu Qcwn QeX QjA Qi8 QN QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Theorem YhXw(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor frames:
mapped s ->YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yau s ->YbH bs tx log bo arr floor ->
Ybf s child msg ->Ycn s bs tx msg fence first frames ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
(forall u,evaluate(YXw,h)=(None,u) ->evaluate(Yc4O,u)=(None,last) ->
forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->
Yl u=Yl w ->Ya e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)frames ->forall b len,Yef s p b len ->YEC h tx log b len) ->
Yj t msg 32=Yj s msg 32 /\YbFy s t child /\Yb1 s t bs tx msg fence first /\
(forall p r,List.In(p,r)frames ->YaJb s t p) /\
Yj t child 160<>panSem.Word(n2w 0) /\Ybf t child msg.
Proof.
intros M Fr Act Empty Links Bounds Ch(owns & R & Seg)Pre Run Caught Err Handler End Seed.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(Yahl s h child bs tx msg fence first owns Fr Fee R)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).

destruct(YfOk s h u child bs pl rows n bo arr tx log buf msg fence first floor frames
Mh Fr(Lh Links)Bounds(Chh Ch)
(ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part))))
(Yarn h u Mh Restore)(Seed u Restore Tail))as(Target & High & Move & Child & Park).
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

destruct(Yahl u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_ & Final & _ & Ct).
split.
{ pose proof R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Room & Top & _).
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart)by
(rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Lim;lia).
unfold Yj in Target|-*;now rewrite(Y6p _ _ _ Fr Change _ Below),Target,(Y6p _ _ _ Fr Fee _ Below). }
split.
- destruct(Yc4N s h u t child Fee High Change)as(H & K0).
split;[intros a A;apply H;[pose proof(proj1 Fr);lia|apply YJ6;auto]|].
intros k I;apply K0;cbn in I|-*;tauto.
- split.
+ intros O Q;exact(proj1(Yahl u t child bs tx msg fence first O Fr Change
(Move O(proj1(Yahl s h child bs tx msg fence first O Fr Fee Q))))).
+ split.
* intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
* split;[|exact(Ct Child)].
unfold Yj;rewrite(f_equal memory End:memory t=memory last);unfold Yj in Flag.
rewrite Flag;intro Eq;injection Eq as E;exact(NZ E).
Qed.
End Qc6K.

Module QaP5.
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
Import QaFi QasL QY QdI Qv2 QZ Qap Qk2 QmP QN Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma Ybxi(x y:T)child bs pl rows n bo arr tx log address builder msg fence first floor:
YG child ->YLC x y child ->YbH bs tx log bo arr floor ->
Yrm x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
Yrm y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first /\
forall b len,YEC x tx log b len ->YEC y tx log b len.
Proof.
intros Fr C(Before & After & Bo & Arr & _)Live.
pose proof C as(G & D & B & _).
pose proof Live as(rn & _ & _ & N & Cap & _ & _ & (h & _ & _ & _ & H & Al & Max & _ & TL & MF & Fst & Limit & _) & _).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply(Y6p _ _ _ Fr C);change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YdTq x y h h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Live _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)Before ltac:(lia)).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- intros b len Sep count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as <-.
unfold Yo in Hp;rewrite G,H in Hp;injection Hp as <-.
rewrite(Yawo x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Seg(Lo & Hi);symmetry;apply Keep;pose proof(YOw y h r c k Ready Seg);lia.
+ intros(off & Io & S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QaP5.

Module Qc6L.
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
Import Qkh QasL Qas Qcj QY QU QdI Qjq Qcz Qv2 QcW Qap Qcc Qj8 QQ QwM Qac Qbp4 QakJ Qcwn QeX QjA Qi8 QN Qaq Qa3 QcC Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ykbi {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
Yiq en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
(Yj en child 160=panSem.Word(n2w 0) ->
Yj mid msg 32=Yj en msg 32 /\
(YbFy en mid child /\
YeG en mid bs tx msg fence first /\
(forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef en p b len ->
forall a,YA b len a ->memory mid a=memory en a)) /\
(Yj mid child 160<>panSem.Word(n2w 0) ->Ybf mid child msg) /\
(Yj mid child 160=panSem.Word(n2w 0) ->Yau mid)) /\
(Yj en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->
Yl mid=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef en p b len ->YEC en tx log b len)).

Lemma Yii3(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped en ->YG child ->Yau en ->YbH bs tx log bo arr floor ->
Ybf en child msg ->Ycn en bs tx msg fence first((parent,prev)::rest) ->
Ykbi en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YcvS en z child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fc Links Bounds Ch Res Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean & Fail).
destruct(classical_dec(Yj en child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact(Clean Z)|].
destruct(YiIL en sn mid child bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest)M Fc Links Bounds Ch Res Eq K C NZ Pre(Fail NZ))
as(Target & (High & Keys & _) & Move & Child & Park).
split;[exact Target|].
split.
- split.
+ split.
* intros a A;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 Fc);lia.
* intros k I;apply Keys;cbn in I|-*;tauto.
+ split;[intros O R;exists O;split;[exact(Move O R)|intros;assumption]|exact Park].
- split;[intros _;exact Child|].
intro Z;exfalso;apply NZ;rewrite <-Z;unfold Yj;symmetry;apply High.
change(w2n Yy)with scratchStart;rewrite frame_offset by(first[exact Fc|lia]);pose proof(proj1 Fc);lia.
Qed.
End Qc6L.

Module Qbp5.
Import Qlc.
Import QyD.
Import QyB Qaz.
Import SourceSemantics Parameters.
Import QcLy QG Qan QaG.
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
Import QaFi Qab5 Qae7 Q2r QasL Qas Qcj QY QT QU QOw QdI QAU Qjq Qcz Qv2 QcW Qap Qcc Qj8 QQ QJ Qac Qbp4 Qc6K QaOf QaP5 Qc6L QeX QjA Qi8 QN Qa3 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YcvV {F}(en z:state 64 F)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first:=
forall result message empty,
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
YaK en child rec((parent,prev)::rest) ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
Yiq en rec parent prev(n2w 2)message ->
forall sn mid,lreach Qcz.finish_body en Yco sn ->Yl sn=Yl en ->
Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->
evaluate(Yco,sn)=(None,mid) ->Yj mid rec 8=panSem.Word prev ->
(Yj en child 160=panSem.Word(n2w 0) ->

(forall d done err h last,
reached Qcz.finish_body en(Yh guestFn_create_finish)d ->
Ya d(strlit "child")child ->Ya d(strlit "msg")message ->Yl d=Yl en ->
evaluate(Yh guestFn_create_finish,d)=(Some(Exception(strlit "EvmErr")(ValWord err)),done) ->
reached Qcz.finish_body en Yact h ->
Yl h=Yl done ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl mid=Yl last ->
forall u,evaluate(YXw,h)=(None,u) ->evaluate(Yc4O,u)=(None,last) ->
forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->
Yl u=Yl w ->Ya e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef en p b len ->YEC en tx log b len)) /\
(Yj en child 160<>panSem.Word(n2w 0) ->
(forall e last snap count,Yl e=Yl en ->witer journal_guard journal_body e last ->
Yl mid=Yl last ->Ya e(strlit "snap")snap ->
FLOOKUP(globals en)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef en p b len ->YEC en tx log b len)).

Lemma Yc2U(start en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->
reached QG.entry_call start Qcz.finish_body en ->
(exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child) ->
Yak en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YasD start(clock z) ->YaQu start ->w2n(YE bs)+59<=w2n tx ->
Ybt en log ->mapped en ->YG child ->Yau en ->YbH bs tx log bo arr floor ->
Ybf en child msg ->Ycn en bs tx msg fence first((parent,prev)::rest) ->
YakC bs tx msg fence first en child rec ->
YcvV en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first ->
YcvS en z child rec parent prev rest bs tx msg fence first.
Proof.
intros Ms Base Low HitEn Cursor Rt Get Clear Gap Names M Fc Links Bounds Ch Res Keys Sites.
refine(Yii3 en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Fc Links Bounds Ch Res _).
intros result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved.
destruct(Sites result message empty Flow Run Chain Empty Link sn mid Path Eq K C Msg Pre Saved)as(Clean & Fail).
split;[|exact Fail].
intro Zero;pose proof(Clean Zero)as Seed.
assert(Z:Yj sn child 160=panSem.Word(n2w 0))by(unfold Yj;now rewrite(f_equal memory Eq:memory sn=memory en)).
destruct(YaqP Qcz.finish_body en sn mid child message(Yac _ _ _ _ Path)
(proj1 M)K C Msg Z Pre)as(d & done & At & Kid & Name & Frame & Branch).
pose proof(eq_trans Frame Eq)as F.
destruct Branch as[(rv & Body & End)|(err & h & last & Body & Hit & Err & Caught & Handler & End)].
- assert(Ret:returned_deposit en en mid child message).
{ split;[exact Zero|exists d,done,rv;auto 8]. }
destruct(YkkI en mid child message bs tx msg fence first((parent,prev)::rest)
M(proj1 Chain)Fc Res Links Ret(YlS7 start en mid z _ child message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _
Ms Base Low HitEn Run Get Clear Gap Names(ex_intro _ floor Bounds)Fc Cursor Rt Res(Keys(proj1(proj2(proj2 Link)))message(proj2(proj2(proj2 Link))))))as(Target & H & Pass & Park & Flag & L).
split;[exact Target|].
exact(conj(conj H(conj Pass Park))(conj(fun NZ=>False_rect _(NZ Flag))(fun _=>L))).
- pose proof(Seed d done err h last At Kid Name F Body Hit Caught Err Handler End)as Dirty.
destruct(Yamm en d done h child err M(proj1 Chain)F Body Caught)as(_ & Fee).
assert(Keep:forall u,evaluate(YXw,h)=(None,u) ->evaluate(Yc4O,u)=(None,last) ->
forall e w snap count,Yl e=Yl h ->witer journal_guard journal_body e w ->
Yl u=Yl w ->Ya e(strlit "snap")snap ->
FLOOKUP(globals h)journal_key=Some(ValWord count) ->w2n snap<w2n count ->
(exists address,Yrm h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first) /\
forall p r,List.In(p,r)((parent,prev)::rest) ->forall b len,Yef en p b len ->YEC h tx log b len).
{ intros u Restore Tail e w snap count E W U S0 N Lt.
rewrite(proj1 Fee)in N.
destruct(Dirty u Restore Tail e w snap count E W U S0 N Lt)as((address & Live) & Sep).
destruct(Ybxi en h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor
Fc Fee Bounds Live)as(L & Move).
split;[now exists address|intros p r I b len Part;exact(Move b len(Sep p r I b len Part))]. }
destruct(YhXw en d done h last mid child err empty bs pl rows n bo arr tx log buf msg fence first floor
((parent,prev)::rest)M Fc(proj1 Chain)Empty Links Bounds Ch Res F Body Caught Err Handler End Keep)
as(Target & H & Pass & Park & NZ & Child).
split;[exact Target|].
split;[split;[exact H|split;[intros O R;exists O;split;[exact(Pass O R)|intros;assumption]|exact Park]]|].
exact(conj(fun _=>Child)(fun E=>False_rect _(NZ E))).
Qed.
End Qbp5.

Module QaSI.
Import QC2 QbT1 Qnb QdA.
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

Definition Ylyg {F}(start x y:state 64 F):=
forall child rec parent prev,
YD x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YG child ->
forall mid ep en r z,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached YU(dec_clock x)Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->clock y<=clock z ->
YD en child ->reached QG.entry_call start Qcz.finish_body en /\Ybhl en child parent /\
forall sn post,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->evaluate(Yco,sn)=(None,post) ->Ypb post child.


Lemma YbRG input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->YbL start x ->YbM(dec_clock x)y j ->Ylyg start x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved & _ & Callbacks).
{ intros c r p pr Act Cur Slot Previous Fc mid ep en result z At Mid Sel Call Route Edge Visit End Body Flow Time Active.
assert(Loop:reached QG.entry_call start Ycc x)by exact(Yn _ _ _ _ _ _ H(Ycf head x Pre)).
destruct(YeF x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(Yn _ _ _ _ _ _ Iter Visit)as Hit.

assert(Late:cut+1+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
destruct(YYR input ctxt s0 k(cut+1)head x ep en D Layout Late H Pre On Iter Route Edge)as(_ & Keys).
destruct Bx as(kid & rec & tail & root & stack & Ex & Rest).
destruct Ex as(_ & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & SW)).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec1))in Cur1.
rewrite Cur in Cur1;injection Cur1 as <-.
unfold YD in Act1,Act;rewrite Act in Act1;injection Act1 as <-.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur).
split;[exact Hit|].
split.
2:{ exact(YcDL input ctxt s0 k(cut+1)en z result c D r Layout CurEn Rlo ltac:(lia)U P Hit Body
(N.le_trans _ _ _ Low Time)Active Fc). }
pose proof(evaluate_clock _ _ _ _ Body)as Bound.
split;[exact(YcDM input ctxt s0 k(cut+1)en c D Layout ltac:(lia)Hit Active Fc)|].
exact(proj1(Callbacks c r p pr Act Cur Slot Previous mid ep en result z At Mid Sel Call Route Edge Hit End Body Flow(N.le_trans _ _ _ Low Time))). }
Qed.
End QaSI.

Module Q59.
Import Qnb QaSI.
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

Definition Ydnh {F}(start x y:state 64 F)bs tx msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
Ycp x parent prev ->Yj y msg 32=Yj x msg 32 /\YaQk x y child parent prev rest bs tx msg fence first.

Definition YbNt {F}(x:state 64 F):=
forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->holds(suspended_output parent rec)(memory x).

Definition Yb8a {F}(start x y:state 64 F):=
forall child rec parent prev,
YD x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
memory x rec=panSem.Word parent ->Yj x rec 8=panSem.Word prev ->YG child ->
forall mid ep en r z,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached YU(dec_clock x)Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->clock y<=clock z ->
YD en child ->reached QG.entry_call start Qcz.finish_body en /\Ybhl en child parent /\
forall sn post,lreach Qcz.finish_body en Yco sn ->
Yl sn=Yl en ->evaluate(Yco,sn)=(None,post) ->Ypb post child.

Definition YfDR(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first:=
forall x y j,QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->YbL start x ->YbM(dec_clock x)y j ->
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
(YasD start(clock y) ->YaQu start ->YbNt x ->Yb8a start x y ->Ydnh start x y bs tx msg fence first) ->
Yj y msg 32=Yj x msg 32 /\Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.

Lemma Yh21 input ctxt s0 k cut head bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->
(forall x,QbE.driver_prefix head x ->cut+1<=clock x ->Y7 x) ->
YfDR start head(cut+1)bs tx msg fence first.
Proof.
intros D start Layout U P Res H Arena x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
refine(YgOG input ctxt s0 k cut head bs tx msg fence first x y j
D Layout U P Res H Pre On Run Ony Low Bx Step Full Floor Own Order _).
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
Qed.
End Q59.

Module QbHx.
Import QbdF.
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
Import Qb9 Qcbt Q1l QL4 Qap Qf7 Qcc QQd Qmz Qbr7 QafS QjA QN Qaq QaxV Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YfAZ(x u z y:T)parent prev rest hp:
YG parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ycp u parent prev ->Yo u hp ->w2n hp<=scratchStart ->
(forall p r,List.In(p,r)rest ->forall b len,Yef x p b len ->w2n b+len<=scratchStart) ->
YQR x u z parent rest ->pop_tail z y parent prev ->
YQR x u y parent rest.
Proof.
intros Fr Low Gap Full Ptr Limit Fit(D & G & W & Park)(E & Grow & Heap & _).
refine(conj(eq_trans E D)(conj(fun low A=>Grow low(G low A))(conj _ _))).
- intros q Q;refine(eq_trans _(W q Q)).
destruct(YxU u parent prev hp q(Yev u parent prev Full)Fr Ptr Q)as[H|H].
+ apply Heap;left;lia.
+ apply Heap;now right.
- intros p r Old b len Part q Cell;refine(eq_trans _(Park p r Old b len Part q Cell)).
apply Heap;left;specialize(Fit p r Old b len Part);unfold YA in Cell;lia.
Qed.

Theorem YhXi(x z y:T)child rec parent prev rest bs tx msg fence first:
YaK x child rec((parent,prev)::rest) ->
Yrv x bs tx msg fence first ->
YG parent ->w2n child+280<=w2n parent ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
Ycp x parent prev ->pop_tail z y parent prev ->
YaQk x z child parent prev rest bs tx msg fence first ->
YaQk x y child parent prev rest bs tx msg fence first.
Proof.
intros C(owns & R & Seg)Fr Gap Low Room Before Effect Paths.
destruct R as(hp & _ & _ & _ & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
change(w2n hp<=scratchStart)in Limit.
assert(Fit:forall p r,List.In(p,r)rest ->forall b len,Yef x p b len ->w2n b+len<=scratchStart).
{ intros p r Old b len Part.
destruct(Bound b len(Seg child rec _ C p r(or_intror(or_intror Old))b len(or_introl Part)))as(_ & _ & Roof);lia. }
pose proof Effect as(_ & _ & _ & Pass).
destruct Paths as[(Span & Move)|(u & v & pl & rows & n & bo & arr & log & builder & M & Ch & I & Call & First & Last & Move & End)].
- left;split;[exact(YfAZ x x z y parent prev rest hp Fr Low Room Before Ptr Limit Fit Span Effect)|].
intros old Rt;destruct(Move old Rt)as(more & Ru & Sub).
exists more;exact(conj(Pass bs tx msg fence first more Ru)Sub).
- right;exists u,v,pl,rows,n,bo,arr,log,builder.
refine(conj M(conj Ch(conj I(conj Call(conj First(conj _(conj Move
(YeA v z y _ _ _ _ _ End(Pass bs tx msg fence first))))))))).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Lim & _).
destruct(YabK u v h M H Al Lim Call)as(k & P & _ & _ & Hi).
destruct First as(D & G & W & _).
pose proof(YmX x u parent prev Before D G W)as Full.
pose proof(Yc6n u v parent prev h child M Fr Gap(proj1(proj1 I))Ch H Lim Al Full Call)as Returned.
exact(YfAZ x v z y parent prev rest k Fr Low Room Returned P Hi Fit Last Effect).
Qed.
End QbHx.

Module QadH.
Import Q4w QQO.
Import Qlc QhC QZ.
Import QyD.
Import QyB.
Import Qan.
Import Qbp5.
Import QakJ QfR.
Import Qbe0 QiD Qaz QaA.
Import QaRk QGU.
Import Qku QuE QalH QxF QaTh Qa5L Qae QwM Qbh Qpa.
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
Import QzZ QaG2 QasL Qa5K QdA Qas QY Qh8 QlI Qep QdI Qgw Qfq Qcz Qjy Qv2 Qdu QiV Qdi Qa1 Qbj Qap Qf7 Qcc QaE QaV Qj8 QaZ Qa5 QQ QbS Qcy Qab Qxg Qcf QJ Qac Qmz Qbp4 Qbr7 QbgM QaUK Qbr9 Q59 QbHx QbdF QjA QN Qbh QnQ QcC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Definition Ybpc {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
forall child rec parent prev rest,YaK x child rec((parent,prev)::rest) ->
YG parent ->w2n child+280<=w2n parent ->
Ya0 y parent prev ->YdV x y parent prev ->
Ycp x parent prev ->
forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->
YPB x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first.

Theorem YbV7(start x y:T)j bs pl rows n bo arr tx log buf msg fence first floor:
mapped start ->base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->
Ybt x log ->mapped x ->YbL start x ->Yt4 start x ->
Yrv x bs tx msg fence first ->YrE x msg ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->
w2n(YE bs)+59<=w2n tx ->Yau x ->
YbH bs tx log bo arr floor ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
Ym4 bs tx msg fence first x ->
Ybpc x y bs pl rows n bo arr tx log buf msg fence first ->
YasD start(clock y) ->YaQu start ->YbNt x ->Yb8a start x y ->Ydnh start x y bs tx msg fence first.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Run Next Step Keys Sites Get Clear Saved Support
child rec parent prev rest Chain Fr Gap St Obs Before.
pose proof Bank as(ev & r & fs & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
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
pose proof(Sites child rec parent prev rest Chain Fr Gap St Obs Before)as Ready.
pose proof(proj1(Ylf _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaJ _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaJ _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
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
assert(Mz:mapped z)by exact(YP _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h & u & H & Catch & U)].
- rewrite <-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Su:Ya0 u parent prev)by(change(Ya0(Yl u)parent prev);now rewrite <-U).
rewrite <-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YboP h u parent prev Mh Fr Room Su Catch))). }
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
destruct(Ykbb en z child rec parent prev rest bs tx msg fence first result empty Me Ce WordEn Fr ltac:(lia)
Room Flow BodyRun Out Fc ltac:(lia)Parked Fields Fit Log Packet Resources RootEn
(ChildEn Fc Child0) (fun u=>YcC6 en u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first RtEn LinksEn Addr)
(Yck3 x en root stack child rec parent prev rest bs tx msg fence first N
ltac:(destruct(proj2 Full _ _ _ Chain)as((_ & _ & (_ & Packets & _) & _) & _);exact Packets)High Transfer)
ltac:(intros post Pass L u Sw;
destruct(Pass(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RtEn)
as(more & Ru & Sub);
exact(YcC6 post u parent prev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yd8 post bs tx msg fence first _ more Ru Sub)L Addr Sw))
Restore Output
(Yc2U start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
Ms Base Low HitEn Cursor RtEn GetZ Clear Addr
(YlK YU(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx)
Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths))as(v & (TargetV & Short) & Tail).
assert(Total:pop_tail v y parent prev).
{ refine(YbMf v z y parent prev Tail _).
refine(YboQ z y parent prev Fr ltac:(lia)Room _).
exact(YcvW z y parent prev Mz Fr ltac:(lia)Room St Exit). }
split.
{ rewrite <-TargetEn,<-TargetV;unfold Yj;apply(proj1(proj2(proj2 Total)));left.
pose proof RtEn as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
refine(YhXi x v y child rec parent prev rest bs tx msg fence first Chain Own Fr Gap ltac:(lia)Room Before
Total(Yhjy x en v child parent prev rest bs tx msg fence first Transfer Short)).
Qed.
End QadH.

Module QaOK.
Import Qa8C.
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
Import QOF Qkh Qcvh Qc3n QatA QaGf Qb9 Qa9P QdA QY Qgw Qia QaK Qa1 Qca Qf7 Qcc QaE QajJ Qj9 QuX QQ QbS QiT QqM Qxg QqV QTj QjA QN Qaq Qbh Qjp Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YeEk {F}(s t:state 64 F)ev rec tail:=
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x) /\
(exists l,YBC t ev rec l /\Yj t ev 88=panSem.Word l).

Lemma Yjp5(s:S)frames:packet_order s frames ->packets_ordered s frames.
Proof.
induction frames as[|[p r]rest IH];[exact(fun _=>Logic.I)|].
intros(_ & O & Sep);exact(conj(IH O)Sep).
Qed.

Theorem YjpZ(start x u:S)lower root stack ev rec tail pc bs tx msg fence first:
let a:=Ybj(Ya2(dec_clock x))pc in
let y:=Yjq(dec_clock x)u pc in
mapped x ->Y7 x ->evaluate(Yz,a)=(None,u) ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YuN start x bs tx msg fence first ->
YeG a u bs tx msg fence first ->
(qbb a ev rec u \/YS7 start a a u ev rec tail lower) ->
YbL start y ->YtQ y ->
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~YD u ev ->~YGE u) ->
YeEk x y ev rec tail ->
Yt4 start y.
Proof.
intros a y M(hp & fp & sp & (Hp & _) & _)Call C N((Bank & X) & Res)Pass Route Next Ord Hot Empty(Heap & Parent).
destruct(X ev rec tail C)as((l & Inv) & Park).
assert(Obs:YdV x y ev rec)by(destruct Route as[((St & H) & _)|(H & _)];exact H).
pose proof(Yo4 x y ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(Move:YeG x y bs tx msg fence first).
{ intros owns R.
destruct(Pass owns(Ya1 x a bs tx msg fence first eq_refl owns R))as(more & T & Sub).
exists more;exact(conj(Ya1 u y bs tx msg fence first eq_refl more T)Sub). }
destruct(Yggz x y root stack ev rec tail l bs tx msg fence first hp
(proj1(evaluate_invariants _ _ _ _ Call)) (Yeo1 a u M Call)N Hp Inv
(Res ev rec tail C)Move Heap Park Obs Hot)as((Fp & Tl & Sep) & Away & Held).
pose proof(YbUb _ _ Next)as B.
destruct Route as[((((Et & Ct & _) & _) & _) & _) | (_ & _ & Capture & child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(lp & Place & Slot).
exact(proj1(Yc5O start y ev rec tail lp bs tx msg fence first B
(conj Et(conj Ct Sp))Held Fp Tl Sep Place Slot Away)).
- assert(Diff:~YD u ev).
{ unfold YD in Et|-*;intro E;rewrite Et in E;injection E as <-.
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Capture Diff fresh Ct)as(_ & _ & Ready).
destruct(YgH7 y child fresh(YP _ _ _ _ Call M)
(Yb74 u y child fresh eq_refl(Ready child Et)))as(Full & lc & Place & Slot).
pose proof(spill_child y child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaK y child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(YccB y ev rec tail Fp Tl)as All.
refine(proj1(Yc5O start y child fresh _ lc bs tx msg fence first B Ct0 _ Full All
(YdIZ y child fresh _(Yjp5 y _(Ord _ _ _ Ct0))Full All)Place Slot
(conj Parent(conj Sep Away)))).
destruct Held as(owns & T & Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
+ injection Pair as <- <-;exfalso;apply(Empty Diff);exists child;split;[exact Et|left;exists b,len;now left].
+ exact(Kept p r I b len Rel).
Qed.

Lemma YdNW(start a u:S)ev rec tail lower:
mapped u ->(qbb a ev rec u \/YS7 start a a u ev rec tail lower) ->
~YD u ev ->~YGE u.
Proof.
intros M[(((Act & _) & _) & _)|(_ & _ & Capture & child & fresh & kind & msg & Act & Cur & _)]Diff.
- exfalso;exact(Diff(proj1 Act)).
- destruct(Capture Diff fresh Cur)as(_ & _ & Ready).
destruct(Ready child Act)as(_ & _ & Seed).
exact(proj2(Seed u M eq_refl)).
Qed.
End QaOK.

Module Qamy.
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
Import QavU Qa0a QY QT QU QeO Qfq QeJ QaK QZ QbF Qap Qf7 Qcc QaE Qgx QQ Qbp QqM Qt3 QaH Q06 QJ Qac QaOK Qmz Q7B QjA QiU QN QEZ Qay QhH Qad Qae Qa7.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YXR {F}(a z:state 64 F)ev rec tail:=
YeEk a z ev rec tail /\
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory z p=memory a p).

Definition Y5O {F} op main(start a:state 64 F)ev rec tail:=
(forall h y r,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
YXR a y ev rec tail) /\
(forall h y exn,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
YD y ev /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\
Ybd y /\YXR a y ev rec tail).

Theorem YjpA op main(start a out:S)ev rec tail hp:
YtC a ev rec tail ->Yo a hp ->scratchStart<=w2n rec ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef a p b len ->
w2n b+len<=scratchStart) ->
List.In op[240;241;242;244;245;250] ->
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
Y5O op main start a ev rec tail ->
evaluate(Yz,a)=(None,out) ->YXR a out ev rec tail.
Proof.
intros Pack Hp Low Bounds Kind Site Fetch M Fe Gap(Success & Failed)Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:Y9D op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YaIM op Valid))as Fn.
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(YyM main start en z op _ _ rv(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(YXR a(Yl z)ev rec tail).
rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YyL main start en z op _ _ exn(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Both:YD(Yl z)ev /\
FLOOKUP(globals(Yl z))(strlit "cur_cont")=Some(ValWord rec) /\
Ybd(Yl z) /\YXR a(Yl z)ev rec tail).
{ rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Both as(Ez & Cz & Bz & (Heap & l & Pl & Slot) & Keep).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(YXR a(Yl out)ev rec tail).
rewrite End;split.
+ split.
* intros p r I b len D q Inside.
change(memory u q=memory a q);rewrite <-(Heap p r I b len D q Inside).
apply Words;destruct Inside as(_ & Inside);specialize(Bounds p r I b len D).
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
split.
-- intros i OffsetIn Alias;subst q;cbn[List.In]in OffsetIn;rewrite Yq in Inside by(change(dimword 64)with 18446744073709551616;intuition lia);lia.
-- intro Alias;subst q;rewrite Yq in Inside by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(Yb5C u ev rec).
assert(Same:forall i,List.In i[8;88;232] ->Yj u ev i=Yj z ev i).
{ intros i I;unfold Yj;apply Words;split.
- intros off Off SameAddr;apply Ydg in SameAddr;change(dimword 64)with 18446744073709551616 in *;
cbn[List.In]in I,Off;intuition lia.
- intro SameAddr;apply(f_equal w2n)in SameAddr;destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in SameAddr by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
exists l;split;[|rewrite Same by(now right;left);exact Slot].
intros b c B Cap;rewrite Same in B,Cap by(cbn[List.In];tauto);exact(Pl b c B Cap).
+ intros p Own High;rewrite <-(Keep p Own High);apply Words.
exact(YaMR a ev rec hp p(Yev a ev rec(proj1 Pack))Fe Hp Low Own).
Qed.

Lemma YdJ7 op main(start a u:S)ev rec tail l bs tx msg fence first:
YaK a ev rec tail ->xinv ev rec tail l a ->Yrv a bs tx msg fence first ->
List.In op[240;241;242;244;245;250] ->
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
Y5O op main start a ev rec tail ->
evaluate(Yz,a)=(None,u) ->YXR a u ev rec tail.
Proof.
intros C(Exec & Pack & _) (owns & R & Seg)Kind Site Fetch Ma Fr Gap Fields Call.
destruct R as(hp & _ & _ & _ & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
refine(YjpA op main start a u ev rec tail hp Pack H(Ycz a ev rec Exec)
_ Kind Site Fetch Ma Fr Gap Fields Call).
intros p r I b len D;change(w2n Yy)with scratchStart in Limit.
exact(N.le_trans _ _ _(proj2(proj2(Bound b len(Seg ev rec tail C p r I b len(or_introl D)))))Limit).
Qed.
End Qamy.

Module Qbbe.
Import QblW Qclq QxF Qa8I Qcwh QbTz Qkb.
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

Import Qcj QT Qadb Qb8 QaK Qap QbV Qgx QbQ Qaj Qask QZh Qte QpV QQ QjR Qab Qai Qao QJ Qbv Qac Qag Qamy QkZ Qaa QaG QN QG Qet QKi Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition Yc3s {F} op(a:state 64 F)ev rec tail:=
forall h y result,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(result,y) ->
( (exists r,result=Some(panSem.Return r)) \/ (exists exn,result=Some(Exception(strlit "EvmErr")exn)) ) ->
YXR a y ev rec tail.

Lemma YknI tail input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
((forall e pre,reached Yz a(Yh(Yaz op))e ->Yl e=Yl a ->
evaluate(YdN(Yh(Yaz op)),e)=(None,pre) ->Yh3 pre ev) ->
(forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
forall site name args,Ydv YhZ name=true ->name<>strlit "extend_memory" ->YJ site name args ->
YcC(YdN(Yh(Yaz op)))h(rjbL h ev rec)site name args) ->
Yc3s op a ev rec tail) ->
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Finish.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YbqT input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YalJ input ctxt s0 k lower a u e e ev rec Yhe(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yaq0 a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YfSr input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0 & Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YhnE _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yaq0 a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
assert(Fields:Yc3s op a ev rec tail).
{ apply Finish.
2:{ intros h At Eq.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
exact(WWcb h _ Kind At(Yn _ _ _ _ _ _ Site At)Eq). }
intros e pre Rl Feq Pre.
set(f0:=Yaz op)in *.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(WRcb e f0 Kind Rl Root Feq)as Rooms.
assert(Ie:rjbL e ev rec e).
{ assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Feq);
split;[exact(conj(Yei a e ev rec MG Ex)(fun q _=>eq_refl))|];
split;[exact(Yej a e ev MG Pb)|];
unfold Y7,YaL in *;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
refine(proj2(YgJO e ev rec Fr Gap e pre f0 Kind Me _ Ie Pre)).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix & Fits)Enter InnerBody Fl.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YEE start x z e site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap Ix Enter InnerBody Fl)|].
exact(YbrK start x z site' ev rec args p ls rt r(proj1 M)Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter InnerBody Fl Fits). }
split.
- intros h y r At Eq Run;exact(Fields h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaL in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
destruct(YcqS start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)
Fr Gap(WWcb h _ Kind At Root Eq)(Yei a h ev rec MG Ex)
(Yej a h ev MG Pb)Ah Run)as((((V & C & E & _) & _) & _) & _).
exact(conj V(conj C(conj E(Fields h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End Qbbe.

Module QadX.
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

Import QDj Qc2A QaIP QT Qel QeJ QaK Qap Qgx QhE Qbr QbZ QbS Qbp Qai QJ Qac Qbbe QkZ QxF QjA Qaa QN Qaq QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.

Definition YMA {F}(s pre:state 64 F)ev:=
forall rec a,YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
Yen ev rec a ->cellP s ev rec a(memory s a) ->cellP pre ev rec a(memory s a).

 
Lemma YdOq(s pre:S)ev:
YMA s pre ev ->
YBW s pre ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0.
Proof.
intros Keep.
assert(Diff:~(w2n ev+80<=w2n ev))by lia.
split.
- intros rec a Fr Gap Cl Hand Cell;split;[|exact(Keep rec a Fr Gap Cl Hand Cell)].
intros owns(_ & _ & _ & _ & _ & _ & _ & Bad & _);contradiction.
- split.
+ intros L(_ & (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & Bad & _) & _) & _);contradiction.
+ intros ws item kb(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Bad & _) & _);contradiction.
Qed.

Definition YkoC {F} op(a:state 64 F)ev(rec:word 64)tail:=
let body:=Yh(Yaz op)in
(forall h,reached Yz a body h ->Yl h=Yl a ->
forall pre rr,evaluate(YdN body,h)=(rr,pre) ->YaU rr ->
YMA a pre ev) /\
(forall h y r,reached Yz a body h ->Yl h=Yl a ->
evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yef a p b len ->
forall x,YA b len x ->memory y x=memory a x).

Lemma YknH input ctxt s0 k lower(a u:S)op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Y7 a ->
(forall e pre,reached Yz a(Yh(Yaz op))e ->Yl e=Yl a ->
evaluate(YdN(Yh(Yaz op)),e)=(None,pre) ->Yh3 pre ev) ->
YkoC op a ev rec tail ->
Yc3s op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp & fp & sp & (Hp & _) & _ & Hi & _)Room(Prefix & Heap)h y r At Eq Eval Flow.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Eval)as Le.
destruct(Yf19 input ctxt s0 k lower a h y(Yaz op)r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(Yn _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le)Kind Nest X Hp Hi
(fun pre rr E L=>YdOq a pre ev(Prefix h At Eq pre rr E L))
(fun pre E=>Room h pre At Eq E)Eval Flow)
as((Place & _) & Frozen & _).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QadX.

Module QbT2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbDs QK8 Qa4m QbjX QeJ QbS Qbp Qamy QadX QeX QN Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgFi(s t:S)ev rec root stack tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y7 s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YMA s t ev ->Ykz s t bs tx msg fence first(fun _ _=>True) ->
YXR s t ev rec tail.
Proof.
intros Nest X(hp & fp & sp & (Hp & _) & _ & Hi & _) (owns & R & Chain)Cells Pass.
pose proof(YdOq s t ev Cells)as Pre.
destruct(YbHk s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre(YWC t ev))as(Keep & _).
pose proof(YdRd s t t ev ev ev ev ev ev ev ev ev ev ev ev ev ev 0 root stack rec tail l hp
Nest X Hp Hi Pre(YWC t ev))as(Place & _).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own & Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.
End QbT2.

Module Qccj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPl QK8 Qb9 Qqa Qan Qnq QdL QaG QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YiSh sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n YF<=w2n bs ->
fresh_output x z hp stop ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
Ykz x z bs tx msg fence first sel.
Proof.
intros Floor Out RM.
destruct RM as(h & old & fresh & warm & L).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
pose proof Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
pose proof(YXT x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0 & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(Yc7 x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_ & _ & Top).
apply(fresh_low _ _ _ _ Out);unfold YA in Cell;lia.
Qed.
End Qccj.

Module QbPH.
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
Import Qkh Qa61 QDj QPl QbjO QK8 Qbdw Qaxv QKJ QbuE Qqa Qan Qap QbQ Qhk QbY QaVX Qnq QdL QQ Qab Qccj QN Qad Qaw Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yf1A sel(x z:S)hp stop bs pl rows n bo arr tx log builder msg fence first:
w2n YF<=w2n bs ->
fresh_output x z hp stop ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
YdG z bs pl rows n bo arr tx log builder msg fence first /\
Ykz x z bs tx msg fence first sel.
Proof.
intros Floor Out(RM & Cache & Idx).
split;[|exact(YiSh sel x z hp stop _ _ _ _ _ _ _ _ _ _ _ _ Floor Out RM)].
destruct RM as(h & old & fresh & warm & L).
pose proof(Yc7 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor
(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- exists stop,old,fresh,warm;exact(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
- exact(YdDc x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
Qed.

Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YbEJ builder(x:S):=
(((Ykc e x ev ev ev ev ev ev rec watch /\
(YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ykz e x bs tx msg fence first sel)) /\
Yab x ev /\Y7 x) /\record_words e x rec).

Lemma YfIY builder second early:
w2n rec<=w2n watch ->mapped e ->YbY e Yc3 Yc2 YF ->w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_cut early second)e(YbEJ builder).
Proof.
intros Level M Layout Floor Fe Gap.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct I as(((_ & _) & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yaa hp size)).
{ destruct I as((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words).
destruct(YbZA x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz & Bz & Az & Wz).
destruct(Yf1A sel x z hp _ _ _ _ _ _ _ _ _ _ _ _ _ Floor Out Ix)as(Iz & Step).
assert(Empty:Qkh.YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz(YhT e x z _ _ _ _ _ sel Pack Step)))(conj Bz Az))_).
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
End QbPH.

Module Qbj3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QaAo Qom QY QT Qkb Qel QhS QZ Qap QbV QbQ Qxp QaV QhE Qbr QQ QjR QjM Qab Qao QJ Qbv Qac Qag QadX QkZ QN QG Qet Qam Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YahI(o:S)ev rec q(x:S):=
cellP x ev rec q(memory o q) /\Yab x ev /\Y7 x.

Lemma YaG5(start x z o:S)site ev rec args p ls rt r q:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec q ->YahI o ev rec q x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YahI o ev rec q z.
Proof.
intros Cs Root Here Mx Fe Gap(_ & _ & Rx & N32 & N40)((Sx & Bank & Cell) & Bf & Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Hz q Rx N32 N40)Cell)]].
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.

Lemma Yk9M(start o e pre:S)f ev r:
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(Yh f)e ->Yl e=Yl o ->
Yab o ev ->Y7 o ->
(forall rec q,YG ev ->w2n rec+104<=w2n ev ->Yel ev rec q ->
Yen ev rec q ->cellP o ev rec q(memory o q) ->
forall site name args,Ydv YhZ name=true ->name<>strlit "extend_memory" ->YJ site name args ->
YcC(YdN(Yh f))e(YahI o ev rec q)site name args) ->
evaluate(YdN(Yh f),e)=(r,pre) ->YaU r ->YMA o pre ev.
Proof.
intros Kind M Site Eq Buf Arena Writers Run Flow rec q Fr Gap Clear Hand C.
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(MG:Yx e=Yx o)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ae:Y7 e).
{ unfold Y7,YaL in *;rewrite(f_equal snd MG:globals e=globals o);exact Arena. }
assert(Empty:forall y:S,Qkh.YeG o y ev ev ev ev ev).
{ intros y owns(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(proj2(proj1(proj1(YcBg o ev ev ev ev ev ev rec q Fr Gap Clear Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre f r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_ & Cell) & _) & B & A)Enter Eval Good.
assert(Keep:YahI o ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgN Yhe _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
exact(YaG5 start x z o site' ev rec args p ls rt out q(proj1 M)Root H
(path_mapped _ _ _ _ Me At)Fr Gap Clear(conj Cell(conj B A))Enter Eval Good).
- exact(Writers rec q Fr Gap Clear Hand C site name args W Ne Here x p ls rt out z At
(conj Cell(conj B A))Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data o e ev rec q _ MG C))Logic.I)
(conj(Yej o e ev MG Buf)Ae)).
Qed.
End Qbj3.

Module QbKM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QblO QK8 QKJ Qom QY Qbiy QhS QZ Qap Qxp QaV QpV QQ QjM Q8P Qao QJ QbPH Qbj3 QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yer0(start x z:S)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->rjbL x ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
record_words x z rec.
Proof.
intros Cs Root Here Mx Fr Gap((Sx & _) & Bf & Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fr Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
intros i Le;unfold Yj;apply Hz;
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;
try(intro Alias;apply(f_equal(@w2n 64))in Alias);
first[rewrite !Yq in Alias by(change(dimword 64)with 18446744073709551616;lia)|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)];lia.
Qed.

Lemma YerV sel(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first builder:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec q ->
YbEJ e ev rec bs pl rows n bo arr tx log msg fence first sel q builder x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YbEJ e ev rec bs pl rows n bo arr tx log msg fence first sel q builder z.
Proof.
intros Cs Root Here Mx Fr Gap Clear((((_ & Cell) & Ix & Pack) & Buf & Ga) & Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YaG5 start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz & Bz & Az).
pose proof(Yer0 start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YcPQ start x z x site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as((D & B & Keys & Writes) & _).
assert(Empty:YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
refine(conj(conj(conj(conj Empty Cz)(conj _ _))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
- pose proof(proj1(proj1(proj1 Cell)))as Ex.
pose proof(proj1(proj1(proj1 Cz)))as Ez.
exact(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Ix)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))).
- exact(YhT e x z _ _ _ _ _ sel Pack(Ya5K sel start x z ev rec site args p ls rt r bs tx msg fence first
Cs Root Here Mx Fr Gap(proj1 Cell)Buf Ga Enter Body Fl)).
Qed.
End QbKM.

Module QbY8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QLy QK8 QeD QY QT QaRj QaY6 QbuD QaKl Qm7 Qan QaK QZ Qap Qhk QUu QpV QsK QQ Qa6 Qab QXQ Qai Qao QJ Qbv QbPH QaUJ Qaa QN QkW QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YfJY sel q input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Yh guestFn_op_create)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->YJ site(strlit "get_account")args ->
YcC(creation_prefix false)e(YbEJ e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie & (Idx & Target) & _)Level Here x p ls rt r z At((((_ & Cell) & Index & Pack) & Buf & Ga) & Words)Enter Body Fl.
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
destruct(YafC input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YHS input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:YeG e z ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- refine(YhT e x z _ _ _ _ _ sel Pack _).
refine(YhT x c z _ _ _ _ _ sel(YnN x c _ _ _ _ _ sel eq_refl)_).
exact(YaoD sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(YvE bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QbY8.

Module QbY9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QLy Qbce QaKi QaeS QK8 Qaxv QKJ QPW QWK QaKl Qkb Qel Qan QaK Qap Qhk QhE QbY QUu Qbr QQ Qa6 Qab Qai QJ QbKM QbY8 QbPH QadX Qaa QN QG Qv7 Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiiZ sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
forall q,Yel ev rec q ->Yen ev rec q ->cellP e ev rec q(memory e q) ->
YbEJ e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ykz e x bs tx msg fence first sel).
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix & Lx);split.
- exact(Ycps x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(YhT e x z _ _ _ _ _ sel Lx
(Yad3 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(YaTR e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(YfIY e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)
e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(YgN YiY _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(YerV sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder
C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+ exact(YfJY sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:YeG e e ev ev ev ev ev).
{ intros y(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(YnN e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma YiiX sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
YMA e pre ev /\record_words e pre rec /\
YdG pre bs pl rows n bo arr tx log builder msg fence first /\
Ykz e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(YiiZ sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(YjR e ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.Ydg in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Watch _ Cls Hand Cell)as(((_ & Result) & _) & Words).
exact(conj Words Result).
Qed.
End QbY9.

Module Qap6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QK8 QeD QKJ QaKl Qau QeJ Qan QaK QbQ Qaj Qhk QawO QbY Qbr QvG Qte QpV QQ QbS Qab Qai QJ Qac Qag QbT2 QhE QadX QbY9 Qamy QeX Qaa QN QG Qv7 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YaUq root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
YXR a pre ev rec tail /\YMA a pre ev /\record_words e pre rec /\
YdG pre bs pl rows n bo arr tx log builder msg fence first /\
Ykz a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor & Order & Ix & _)Target Chain pre r Run Flow.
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
destruct(YiiX(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells & Words & Index & Pack).
assert(Q:YMA a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite <-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yx HostMemory.HostMemory)Ea)Cell). }
pose proof(YhT a e pre _ _ _ _ _ _(YnN a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YgFi a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass)
(conj Q(conj Words(conj Index Pass)))).
Qed.
End Qap6.

Module QbKN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QadX QLy Q0F QK8 QeD QKJ QT Qke Qb8 QeJ QaK Qgx QbQ Qaj Qhk QaV QUu Qte QaM QQ QbS Qab Qai QJ Qac Qag Qap6 Qa5S QzO Qamy QeX Qaa QN QG Qv7 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition Yeky(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=
forall pre caller ls rt mid,
evaluate(creation_prefix d,e)=(None,pre) ->Yx pre=Yx caller ->
caller_path YiY(YBE d)caller(Ye1 d)e ->
QJ.entry_call caller(strlit "generic_create")(creation_args d)Yby ls rt ->
reached(Ye1 d)e Yby(set_locals ls(dec_clock caller)) ->
YZf caller(set_locals ls(dec_clock caller))mid t r ->
YXR a pre ev rec tail ->YMA a pre ev ->record_words e pre rec ->
YdG pre bs pl rows n bo arr tx log builder msg fence first ->
Ykz a pre bs tx msg fence first(fun _ _=>True) ->
YXR a t ev rec tail.

Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first builder d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
Yeky a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->
YXR a t ev rec tail /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yaw t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(YaNh input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St & _) & _) & _)|((v & Bad) & _)];[exact St|discriminate Bad]. }
pose proof(YaUq root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YO0 e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields & Cells & Words & Index & Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.

Lemma YihB root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
(forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(Ye1 d)e ->
Yl e=Yl a ->YHD d e ev rec ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
Yeky a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Ye1 d)by(rewrite Kind;destruct d;reflexivity).
unfold Y5O;rewrite Decl.
assert(Exit:forall e t r,reached Yz a(Ye1 d)e ->
Yl e=Yl a ->evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
YXR a t ev rec tail /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yaw t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
exact(creation_packet_exit root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first builder d r
D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain ContextE Run Flow
(After d e t r Kind At Eq ContextE Run Flow)). }
split.
- intros h y v At Eq Run;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run.
destruct(Exit h y _ At Eq Run eq_refl)as(Fields & Stack).
destruct(Stack ex eq_refl)as((V & C & E & _) & _).
exact(conj V(conj C(conj E Fields))).
Qed.
End QbKN.

Module Q8V.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL Qaa3 QDj QZi QK8 QaE6 QeD QKJ QY QT Qke QaQI QaY6 Qbcr Qbbd Qm7 Qel Qan QaK QZ QbF Qap Qbu QaE QWz Qhk QhE Qj9 QsK QQ Qa6 Qab QFb Q3P QXQ Qai Qao QJ QaUJ Qis Qaa QN QkW Qa3 QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition creation_cells(a x:S)ev:=
forall rec q,YG ev ->w2n rec+104<=w2n ev ->Yel ev rec q ->
Yen ev rec q ->(forall i,List.In i Yjf ->q<>(ev+n2w i)%w) ->
cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).

Definition YrK(a e o:S)ev rec bs pl rows n bo arr tx log builder msg fence first(x:S):=
qbb o ev rec x /\creation_cells a x ev /\record_words e x rec /\
YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ykz a x bs tx msg fence first(fun _ _=>True).

Lemma Yamy(a e o x z:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z ->
(forall q,w2n rec<=w2n q ->memory z q=memory x q) ->
creation_cells a x ev ->record_words e x rec ->
creation_cells a z ev /\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
refine(conj(proj1(proj1 Iz))(conj _(eq_trans(High q(proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma YcNb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YD h ev ->Ybd h ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YJ site(strlit "get_account")args ->
Yha(before_mark gc_m1 Yby)h
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(Ix0 & Quiet & Words & Index & Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Ydr8 input ctxt s0 k lower a u h o ev rec gc_m1 Yby site args
Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ybdo h x site args(proj1 M)At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(YrB a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Index))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yh2 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Yk7 bs tx msg fence first h c addr
(Yt6 h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(YafC input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_ & Post & _).
destruct(YeK x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YHS input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz). }
destruct(Yamy a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YhT a x z _ _ _ _ _ _ Pack _).
refine(YhT x c z _ _ _ _ _ _(YnN x c _ _ _ _ _ _ eq_refl)_).
exact(YaoD(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(YvE bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End Q8V.

Module QbgN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qamg QvG QOF QDj QLy Q0F QaKi QaeS QK8 QKJ QPW QY QU Qke QWA QeJ QCD Qhk QaV QhE QQu QUu Qbr QaM QQ QbS Qab QJ Qac Qag QbKN Qamy QaOK QbT2 QadX QeX QN Qv7 Qaw Qa7.
Import Q8V Qa8A QaEf Qart QbjX QWz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YcMW(a mid t:S)ev rec tail:
Yl t=Yl mid ->YXR a mid ev rec tail ->YXR a t ev rec tail.
Proof.
intros E;unfold YXR,YeEk,YBC,Yj.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.

Lemma YdpG(s t:S)ev rec root stack tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y7 s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
creation_cells s t ev ->Ykz s t bs tx msg fence first(fun _ _=>True) ->
YXR s t ev rec tail.
Proof.
intros Nest X(hp & fp & sp & (Hp & _) & _ & Hi & _) (owns & R & Chain)Cells Pass.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Keep:YZt s t ev).
{ intros x Own High.
destruct(Y4g s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls & Away & Cell).
destruct(YDs s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_ & Hand & _).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(YcFq s t ev rec tail l Fr Gap X(fun x=>Cells rec x Fr Gap)Keep)as(Place & _).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own & Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.

Lemma Yihc root stack tail l(a mid post w:S)ev rec bs tx msg fence first r:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
creation_cells a mid ev ->Ykz a mid bs tx msg fence first(fun _ _=>True) ->
Yl post=Yl mid ->mapped post ->
evaluate(QCD.after_started,post)=(r,w) ->YaU r ->
YXR a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _(f_equal(@Yx HostMemory.HostMemory)E)(Quiet z q F G Cl H Away C)). }
apply(YdpG a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(YZZ _ post w ev z 1 _ q _ started_tail_checked M F G(proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(YjR a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.Ydg in Alias;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qa7.Ydg in E0;change(dimword 64)with 18446744073709551616 in *;cbn[Yjf List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(YhT a mid w _ _ _ _ _ _ Pass _).
refine(YhT mid post w _ _ _ _ _ _(YnN mid post _ _ _ _ _ _ E)_).
exact(Yad3 post w _ _ _ _ _ _(refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.

Definition Yiik(a mid:S)ev rec tail bs tx msg fence first(rr:option(result 64)):Prop:=
(creation_cells a mid ev /\Ykz a mid bs tx msg fence first(fun _ _=>True)) \/
((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\
YXR a mid ev rec tail).

Definition YfIU(a e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=
forall en mid rr,
reached(Ye1 d)e Yby en ->
evaluate(Yby,en)=(rr,mid) ->Yaf rr ->
YMA a en ev ->record_words e en rec ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ykz a en bs tx msg fence first(fun _ _=>True) ->
Yiik a mid ev rec tail bs tx msg fence first rr.

Lemma Yifp root stack l(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->mapped e ->Yaf r ->
YfIU a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->
Yeky a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(z & Exec & Eq).
rewrite Pre in Exec;injection Exec as <-.
assert(C:YMA a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- apply(YcMW a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q & P)|(_ & Result)];[|exact Result].
exact(YdpG a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:Yl post=Yl mid)by exact(QWA.frame_set_var mid _ val _).
apply(YcMW a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q & P)|([Eq|(ex & Eq)] & Result)].
+ assert(Mp:mapped post)by exact(YP _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
exact(Yihc root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+ injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r post w _ Hs Tail)as(ret & ->).
refine(YcMW a mid w ev rec tail _ Result). rewrite(QCD.started_skip post w ret Hs Tail). exact F.
+ discriminate Eq.
Qed.
End QbgN.

Module QTf.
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
Import QhC QeD QY QU Qan Qhk QIz QN QdY Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YTq(w:S)bs pl rows n bo arr tx log builder msg fence first:
Yu0 w msg ->YdG w bs pl rows n bo arr tx log builder msg fence first ->
Ybu w bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs /\
exists m ca sender sp fp,Ya w(strlit "cm")m /\
Yj w m 32=panSem.Word ca /\Yb4 w bs tx msg fence first ca /\
Yj w m 16=panSem.Word sender /\Ycv bs tx msg fence first w sender /\
Ya w(strlit "child_mark")sp /\Ya w(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b & pl0 & rows0 & n0 & bo0 & arr0 & t & log0 & builder0 & f & i & m & ca & sender & sp & fp &
(R0 & _ & Fields & Links) & _ & Floor & Cm & Addr & K & Snd & Key & Rest) (R & _ & Reads).
pose proof R as(hp & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fence & Msg & Bound & B & T & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & T0 & _).
rewrite B in B0;injection B0 as <-;rewrite T in T0;injection T0 as <-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,Yb4 w bs tx msg f i k ->Yb4 w bs tx msg fence first k).
{ intros k(Al & Low & X & (h & old & fresh & warm & P & A & L & G & _ & _ & _ & _ & Tail) & Own).
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End QTf.

Module QauM.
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
Import Qbif QhC Qbnt Q2R QzY QawR QazK QK8 QeD QAs Qb9 QeH QT QBZ QU Qap4 Qan QaK Qaj Qvz Qhk QQ QbZ Qa6 Qab Qai QJ Qac Qag QbW QaUJ Qaa QN Qaq QdY QG QaO Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yarz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->YdG s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & Read & Floor & Links) (_ & Gap).
refine(conj R(conj _ Read)).
destruct R as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh _ Tx Member)as(pre & item & post & ListEq & (Slot & Size & _)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h & row & H & Cell & Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(Ya6 s hp h item row(proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj(proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.

Theorem YjND input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
Yrk en t bs tx msg fence first.
Proof.
intros D start Site Path(R & Ix & Fields & Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YUr input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:Yol tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(YbEH en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(Ydph en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YdAj input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ykz s t bs tx msg fence first(fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(YUr input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J))as Order.
pose proof(Yarz s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\Ykz s z bs tx msg fence first(fun _ _=>True)).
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
- refine(YhT s g z _ _ _ _ _ _(YnN s g _ _ _ _ _ _ E)_).
exact(YaoD(fun _ _=>True)input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor ca(YvE bs tx msg fence first g ca Kg(proj1(proj2 L)))Arg
(Yh2 s g _ _ _ _ _ _ _ _ _ _ _ _ IxS(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb2 z u _ _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(YjND input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Move.
refine(YhT s z t _ _ _ _ _ _ Rz _).
pose proof(Ypv z u t _ _ _ _ _(Yxg z u _ _ _ _ _ hp top Frame)
(Ypv u last t _ _ _ _ _ Move(Yu6 last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt & Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End QauM.

Module QaSJ.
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
Import QhC QzY QbYH QK8 QAs QaJT QeH Qks QY QU Qbiw QMa Qbix Qan QaK QQ QbZ Qab Qai QJ QauM Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YbE3 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YfX s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yb4 s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(YfX,s)=(None,z) ->
Ykz s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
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
pose proof(YeD9 c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YdAj input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(YhT s e z _ _ _ _ _ _ _
(YhT e f z _ _ _ _ _ _ Nonce(YnN f z _ _ _ _ _ _ F))).
assert(Move:Yrk s e bs tx msg fence first).
{ refine(Ypv s a e _ _ _ _ _(Yu6 s a _ _ _ _ _ A)_).
refine(Ypv a b e _ _ _ _ _(proj2 Step)_).
refine(Ypv b c e _ _ _ _ _(Yu6 b c _ _ _ _ _ B)_).
exact(Ypv c v e _ _ _ _ _ Marked(Yu6 v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' & W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QaSJ.

Module QatQ.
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
Import Qbe QhC QaVr QaKi Qba7 QK8 QPW Qb9 QT QU Qan Qaj Qhk QQ Qab QXQ Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YcMQ sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Yb4 en bs tx msg fence first target ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ykz en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Time Sponge Ix Addr Created Sp Low Run.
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
pose proof(Yb2 en x bs tx msg fence first target(Ya1 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YkJ x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx & Bl).
pose proof(Yb87 sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target Tx Bl eq_refl(proj1 I))as Keep.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(YcxG input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first
D At(proj1 I)(or_intror Tx)eq_refl Sp G(N.le_trans _ _ _ Low G)U P B(N.le_trans _ _ _ Time Ck)). }
refine(Y1E en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YhT en y last _ _ _ _ _ sel(YhT en x y _ _ _ _ _ sel(YnN en x _ _ _ _ _ sel eq_refl)Keep) (Yad3 y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QatQ.

Module QbDN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QaA QIX QUL QhC QK8 Qb9 QfR QY QU QaiJ QbDJ QmD Qap Qhk QvG QQ QOR Qbq Qac QN Qar Qad Qcd Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_packet sel {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ys4,s)=(None,t) ->
Ykz s t bs tx msg fence first sel /\
(forall q,w2n Yy<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _ & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
destruct(Y92 s t ev(Yv r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yv r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yhs s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(YcjN en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(YhY en bs tx msg fence first O X Rm
(Ya1 s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YdSl en fin bs tx msg fence first r hp ca(n2w 1)rv Both Bs Tx Msg
Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)as(Post & Keep & _).
split.
+ exact(Yd8 t bs tx msg fence first X Both
(YgR fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+ intros b len q Part _ _ Cell.
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin), (Keep b len q(or_intror Part)Cell).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(YcfI en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
Qed.
End QbDN.

Module Qbsa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import QbL QaB QUL QhC QK8 QY QT QU Qke QaiJ QacO QmD Qap Qbu QvG QsK QQ QjK Qao QJ Qac Q8V QbDN Qis Qi8 QN QkW Qa3 Q7j Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcNd(s z:S)p ls rt rv:
mapped s ->QJ.entry_call s(strlit "warm_address")QUL.Ynr p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists t,evaluate(Ys4,s)=(None,t) /\Yl t=Yl z.
Proof.
intros M(vs & Args & Look & Tick)Run.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
assert(Value:rv=ValWord(n2w 0)).
{ set(en:=set_locals ls(dec_clock s))in *.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaB warm_mark _ en z rv eq_refl Run)as(mid & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as E _;exact(eq_sym E)|discriminate End]. }
subst rv;apply N.eqb_neq in Tick.
unfold Ys4;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.

Lemma Ydp0(a e o s:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
YJ site(strlit "warm_address")args ->
Yha(before_mark gc_m2 Ygs)s
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route(Ix & Quiet & Words & Idx & Pack)Enter Body Fl.
assert(E:x=s /\args=QUL.Ynr).
{ change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(YdpZ s o ev rec site _ M Fr Gap
(YbW8 s ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Link)Here
s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(Y0x(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YcNd s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YeK s ev rec Ex)as(sp & _ & Low & High).
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(_ & _ & It & _).
destruct(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(Pass & Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite <-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n Yy)with scratchStart;lia. }
destruct(Yamy a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj(Yfh t z _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)_)))).
refine(YhT a s z _ _ _ _ _ _ Pack _).
exact(YhT s t z _ _ _ _ _ _ Pass(YnN t z _ _ _ _ _ _(eq_sym Exit))).
Qed.
End Qbsa.

Module QbgO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaKi QPb QK8 QPW Qas QY QT Qn9 QU QZ Qap QaJ QaF QbV QWz Qbr Qj9 Qsb QQ Qpp QgR Q8P Qag Q8V Qj6 QN Qav Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YbW5(x z:S):
YG ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::Yjf) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep(Ix & Quiet & Words & Idx & Pack)Iz.
assert(Low:Yk5 x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+ assert(Eq:forall j,List.In j[8;232] ->Yj z ev j=Yj x ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydg in Eq;
cbn[Yjf List.In]in J,I;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+ refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i[<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite <-(Words i L);unfold Yj;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[Yjf List.In]in J;intuition lia).
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal(fun g=>FLOOKUP g k)G)
ltac:(now rewrite G)D B(proj2(proj2(proj2 Low))))).
- exact(YhT a x z _ _ _ _ _ _ Pack
(Yad3 x z _ _ _ _ _ _(refund_memory x z Low))).
Qed.

Lemma YbW4(x z:S):
YG ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->
memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(YbW5 x z Fr Gap(f_equal snd E:globals z=globals x)D B
(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YoF o x z ev rec E(proj1 L))).
Qed.

Lemma YfKb(x z:S)dst val r:
YG ev ->w2n rec+104<=w2n ev ->YuS[64;72;184]dst val=true ->
Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaU r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(Ybly x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i & wv & In & -> & ->).
refine(YbW5 x z Fe Gap(proj2(Ybi _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Yjf]in In|-*;tauto.
Qed.

Lemma YfJ9(x z:S)r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Live x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(Ybj2 x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qav.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbI _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YbW5 x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Yjf List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End QbgO.

Module QbDO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas Qap QWz QTs QatO Qsb QQ Qab Q3J Qao Qbv Q8V QbgO QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma Yek4 root(h:S)site f args:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
YJ site f args ->YcC root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i(184::Yjf) ->q<>(ev+n2w i)%w) ->
forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Yjf List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YaAb root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(YbW5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(YaF8 c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YF7 c z ev _ YabE r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yau6 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YamB Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(YbW5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(YbE8 c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YF7 c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
End LocalWrite.
End QbDO.

Module QblY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QK8 Qaqy Qas Qap Qsb QQ Q8P Qao Qbv Q8V QmP QN QBl Qk5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YdpV root(h:S)site f args:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
YcE f=true ->YJ site f args ->YcC root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix & Quiet & W & Idx & Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(YTY root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(YCm root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(YBk root h ev rec' q _ M Fr G(proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(YahD root h ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Check Here x p ls rt r z At(conj Sx(W i I))Enter Run Flow)).
- refine(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1 Sx))Idx)_ _ D B Low)).
+ intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ apply Keys;now left.
- refine(YhT a x z _ _ _ _ _ _ Pack _).
apply Yaxd.
+ intros X R;refine(Yiz x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+ intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End QblY.

Module QbAn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QeD Qas Qxl QeL Qke QaaD Qan QaK Qap Qbu QFp Qbr Qqw QxX QQ Qa6 Qab Qai Qao QJ Qasl Q8V QbDO QbgO QblY Qaj0 Qis QN Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma Ydpt(s t:S)stmt r writers:
Yj7 YJt(YEw writers)stmt=true ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Live s ->
(forall site f args,writers f=true ->YJ site f args ->
Yha stmt s Live site f args) ->
evaluate(stmt,s)=(r,t) ->YaU r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YbW4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(YEG stmt s Live(fun p=>YJt p || arithmetic_read_only(arithmetic_reader 5)p)
(YDL(YEw writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YJt in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply Ya8C in Rc;subst q.
exact(YfJ9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(YfKb a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply YsG;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold YEw in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply YsG.
exact(YdpV a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply YsG.
exact(Yek4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_introl Cg)Here).
+ apply bool_decide_spec in Credit;apply YsG.
exact(Yek4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_intror Credit)Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.

Lemma Yiha input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaU r ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(Ydpt a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r YXj
(proj1 Yacv)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(YcNb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QbAn.

Module QbAo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeD Qci Qr1 Qas QjN Qxl Qke QaaD Qan QaK Qap Qbu QaV QBF Qbr QaM QQ Qa6 Qab Qai Qao QJ Qac Qag Qasl Q8V QbAn QbgO Qaj0 Qis QN QG QRJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YfKa(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaU v ->Live y) ->
Yj7 YJt(YEw arm)yes=true ->
(forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->
Yha yes u Live site f args) ->
reached Yby en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached Yby en b m /\Live m /\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached Yby en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(YCt _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YP _ _ _ _ Exec Ms)as Mp.
refine(YbW4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaU v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(Ydpt a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YbW4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma Yig9 input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached Yby h Ygs m /\P m /\evaluate(Ygs,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(YfKa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r
(fun _=>false)M Fr Gap C1 _(proj1(proj2 Yacv))_(reached_root _ _)Run Flow).
- intros y v;exact(Yiha input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v
D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma Yihb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached Yby h Ygs m ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site f args,YL5 f=true ->YJ site f args ->
Yha(before_mark gc_m2 Ygs)m
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) ->
(forall x,reached Yby h gc_col x ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha gc_col x
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached Yby h YcN m /\P m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(Yig9 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct Yacv as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygs,m)=(v,y) ->YaU v ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(Ydpt a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v YL5
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(YfKa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r
YNR M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YNR in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(YbW4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End QbAo.

Module Qas2.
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
Import QbL QUL QhC QK8 Qb9 QT QU QbnS Qke QaaD QbeX QajZ QakI QaiJ QacO Qm7 QmD QaK Qap Qbu QaV QvG QsK QQ Qab Qai QjK Qao QJ Qac QatQ Q8V Qbsa QbAo Qis Qi8 Qaa QN QkW Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YcMP input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Y7y s ev bs tx msg fence first ca ->
YJ site(strlit "is_account_alive")args ->
Yha(before_mark gc_m2 Ygs)s
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0 & Quiet & Words & Ix & Pack)Enter Body Fl.
assert(Read:YaAw s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(YeoE input ctxt s0 k lower a u s o ev rec gc_m2 Ygs site args
D U P Site R DRun Low M Fr Gap Here(YbWX s ev M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(Yg5 _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(Y5h s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yhw(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(Yfh w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeK w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(YcMQ(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
pose proof(proj1(YbEK input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(Yamy a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(YhT a w z _ _ _ _ _ _ Pack _).
exact(YhT w en z _ _ _ _ _ _(YnN w en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma YijB input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y3S h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->Yjr h msg 152 ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached Yby h Ygs m ->
Y7y m ev bs tx msg fence first ca ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site args,YJ site(strlit "account_deployable")args ->
Yha(before_mark gc_m2 Ygs)m
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) ->
(forall x,reached Yby h gc_col x ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha gc_col x
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached Yby h YcN m /\P m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
refine(Yihb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yb35 input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Link & T & Arg & C & _).
exact(Ydp0 a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YcMP input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qas2.

Module QbKO.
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
Import Qa8H QbL QPY QUL QhC QRK Qb9 QT QU QbnS Qan QZ Qap QaE Qhk QvG QQ Qa6 QFb Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YbE1 input ctxt s0 k lower(s z:S)b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->w2n YF<=w2n bs ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yb4 s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->
Yah bs tx ->YD s ev ->
QJ.entry_call s(strlit "is_account_alive")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
let q:=set_var(strlit "alive")val(set_locals(locals s)z)in
YD q ev /\YdG q bs pl rows n bo arr tx log builder msg fence first /\
Yb4 q bs tx msg fence first ca /\Ya q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev(vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YbEK input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & _).
pose proof(Yb2 en z bs tx msg fence first ca Pass
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(YD z ev);unfold YD.
rewrite(Y3F en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- refine(conj(Yfh z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb2 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Lemma YbEZ(s t:S)ev bs pl rows n bo arr tx log builder msg fence first ca:
YG ev ->YD s ev ->gas_step s t ev ->YXG s t ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yb4 s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->
Yb4 t bs tx msg fence first ca /\Ya t(strlit "contract_address")ca.
Proof.
intros Fr Act(G & D & B & W)Names Ix Created K.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
split;[exact(YQl s t bs tx msg fence first ca Pass Created)|].
unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
End QbKO.

Module QbT3.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QaA Qa07 QbjM QbwL QK8 Qb9 QbjN QfR Qbdv Qbdu Qaqv Qaia QT QU QbuC QbKL Qan QaE Qaj Qhk QvG QQ QbZ Qab Qai QJ QfY Qac Qnu Qaa QN Qaq Ql2 QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem Yh0K sel input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YD s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YeR s bs 72 20 key ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ykz s t bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[exact(YnN s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(Ynf s x bs 72 20 key Ex Bk)as Bx.
pose proof(YbFw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfh s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YbpR input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & ws & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold Yo in H,HH;rewrite H in HH;injection HH as <-.
destruct(Ya8T input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop & Out).
destruct(Yd5i a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(Yfh y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib & Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High),
(f_equal memory Ea:memory a=memory y),(YazT x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell),
(f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n Yy)with scratchStart;lia]. }
intros X Old.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(YhY x bs tx msg fence first O X R
(Ya1 s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Ya3I x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y & Keep).
pose proof(Yd8 y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(Ya1 b t _ _ _ _ _ Et X
(Pass X(Ya1 y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy & _ & _ & _ & PtrY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in PtrY;rewrite H in PtrY;injection PtrY as <-.
destruct(Bounds base len Own)as(_ & _ & EndB).
unfold YA in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell),
(f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End QbT3.

Module QbKP.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QaV9 QhC Qa07 QK8 Qb9 QT QU QaY6 Qan QTN QaE Qaj Qhk QvG QQ QbZ Qa6 Qab QXQ Qai Qaf QJ QbT3 QaUJ Qe4 Qnu Qaa QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem YenK sel input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YD en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Yah bs tx ->Ya en(strlit "addr")target ->
Yb4 en bs tx msg fence first target ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ykz en z bs tx msg fence first sel /\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb2 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(YafC input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfh en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfh mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb2 e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(YST mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YD x ev).
{ change(YD mid ev);unfold YD;rewrite(Ysn e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YJO e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(Yh0K sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key
(Ynf mid x _ _ _ _ eq_refl Bk)Ixx)as(P2 & High).
pose proof(Yfh en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YkJ e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
split.
- pose proof(YaoD sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
refine(YhT en e z _ _ _ _ _ _(YnN en e _ _ _ _ _ _ eq_refl)_).
refine(YhT e mid z _ _ _ _ _ _ P1 _).
refine(YhT mid x z _ _ _ _ _ _(YnN mid x _ _ _ _ _ _ eq_refl)_).
exact(YhT x last z _ _ _ _ _ _ P2(YnN last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(YHS input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(proj1 Ie)target(or_intror Tx)eq_refl Sp H ltac:(lia)U P Get ltac:(lia)).
Qed.
End QbKP.

Module QbKQ.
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
Import QbL QaKI QUL QhC QK8 Qb9 QT QU Qke QaRi Qbr5 QbnT Qbxo QajZ QakI QaiJ QacO QmD QcK QaK Qap Qbu QaE QaV QvG QsK QQ QbZ QeV Qab Qai Qbq QjK Qao QJ Qac Qas2 QbKO QbKP Q8V QbA Qis Qi8 Qaa QN QkW Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YcMV input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Y7y s ev bs tx msg fence first ca ->
YJ site(strlit "account_deployable")args ->
Yha(before_mark gc_m2 Ygs)s
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0 & Quiet & Words & Ix & Pack)Enter Body Fl.
assert(Read:YaAw s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(YeoD input ctxt s0 k lower a u s o ev rec gc_m2 Ygs site args
D U P Site R DRun Low M Fr Gap Here(YcjV input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite Y9y,Yae2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(Y5h s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YD w ev).
{ destruct(Y92 s w ev(Y8(memory s)ev 168)ca M K0 Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YD;rewrite(f_equal globals Exit:globals w=globals endw),
(YUD en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YbE1 input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YP _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(YP _ _ _ _ Call(YP _ _ _ _ Warm M)).
destruct(Ya3H ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(YbEZ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yfh x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeK x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YenK(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass & High).
destruct(Yck1 input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_ & Post & _).
destruct(Yamy a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q & WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(YhT a x z _ _ _ _ _ _ Pack _).
exact(YhT x en z _ _ _ _ _ _(YnN x en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma YijD input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y3S h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->Yjr h msg 152 ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall x,reached Yby h gc_col x ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha gc_col x
(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached Yby h YcN m /\P m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _).
refine(YijB input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YcMV input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End QbKQ.

Module QatR.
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
Import QbL QZi QhC QzY QK8 QeD Qb9 QeH QT QU Qke Qap4 QQC QKT Qa9V Qas0 QAZ Qan QaK Qap Qbu Qhk Qj9 Qsb QsK QQ QbZ QeV Qab Qai Qao QJ Qald QauM Q8V Qis Qaa QN QkW QdY Qa3 QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YbcV(x:S)child bs pl rows n bo arr tx log builder msg fence first:
YG1 x child msg ->YdG x bs pl rows n bo arr tx log builder msg fence first ->
Ybu x bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs /\
exists sender,Ya x(strlit "sender_address")sender /\Ycv bs tx msg fence first x sender.
Proof.
intros(b & pl0 & rows0 & n0 & bo0 & arr0 & t & log0 & builder0 & f & i & ca & sender &
_ & _ & (R0 & _ & Fields & Links) & Name & Key & _ & Floor & _) (R & _ & Reads).
pose proof R as(hp & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fence & Msg & Bound & B & T & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & T0 & _).
rewrite B in B0;injection B0 as <-;rewrite T in T0;injection T0 as <-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
exists sender;split;[exact Name|].
destruct Key as[Sep|(Al & Low & X & (h & old & fresh & warm & P & A & L & G & _ & _ & _ & _ & Tail) & Own)];[now left|right].
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))).
Qed.

Lemma YcM5 input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=YcN /\root=before_mark YrQ YcN) ->
reached Yby en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YG1 h child msg) ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha root h(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child & Packet)
site args Here x p ls rt r z Route(Bank & Quiet & Words & Ix & Pack)Enter Body Fl.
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
assert(Bz:Qj9.qbb o ev rec z).
{ refine(Yb4q input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(YoF o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(YeK x ev rec(proj1(proj1 Bank)))as(sp & Sp & LowSp & Hi).
destruct(YbsP input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post & High).
destruct(Yamy a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q & W).
pose proof(proj1(YUr input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(Yarz z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(YhT a x z _ _ _ _ _ _ Pack _).
refine(YhT x c z _ _ _ _ _ _(YnN x c _ _ _ _ _ _ eq_refl)_).
exact(YdAj input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QatR.

Module Qclt.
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
Import QhC QU Qke Q7d QAZ QakI QmD QaK Qbu QaV QQ Qab Qai Qao QJ Qac Qald QbKQ QatR Q8V QaqW Qap5 Qis QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YifJ input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
let Q:=YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists m last,reached Yby en YcN m /\Q m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last /\
(exists child,YG1 m child msg) /\
(forall site args,YJ site(strlit "increment_nonce")args ->
Yha(before_mark YrQ YcN)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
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
pose proof(YcM5 input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R Body Low M Fr Gap)as Nonce.
destruct(YijD input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))
Run Flow)as[Done|(m & last & Visit & Live & Tail & End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcN m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End Qclt.

Module QauT.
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
Import QK8 QzH QkI Qqi QT QbHo Qkb Qau QaK Qap Qbu Qaj QQ QeV Qab Q8P Qai QfO Qao QJ Q8V Qis Qov Qaa QmP QN QkW Qa3 QdO QG QnL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcMS input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->
Yha(before_mark mark body)h(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix & Quiet & Words & Idx & Pack)Enter Body Fl.
pose proof(YcOu input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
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
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(Yamy a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz & Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+ intros key I;cbn[Ylu List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(YhT a x z _ _ _ _ _ _ Pack _).
apply Yaxd;[|intros b _ L;exact(Keep b L)].
intros X R;refine(Yiz x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yxv List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QauT.

Module Qbj4.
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
Import QhC Qci Qr1 QjN Qkg QU Qke QaaD Q7d QAZ Qamf QmD QaK Qbu QaV QBF Qbr QaM QQ Qab Qai QJ Qac Qag Qclt QauT Q8V Qas1 QbAn QbgO Qaa QN QG QRJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark YrQ YcN).

Theorem YdpB input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
let Q:=YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists h z w last v,reached Yby en YcN h /\Q h /\Yl t=Yl z /\
evaluate(YcN,h)=(r,z) /\reached YcN h Yhr w /\Q w /\
evaluate(Yhr,w)=(v,last) /\Yl t=Yl last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(YifJ input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h & z & At & Bank & Rest & Exit & Info & Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaU v ->Q pre).
{ intros pre v Prefix Good.
refine(Ydpt a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v YRf
Ybz4 Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YcMS input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first YrQ YcN site args
D U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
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
exact(YbW4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
refine(YbW4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap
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
End Qbj4.

Module QbT4.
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
Import QhC QEr QU Qke Qamg Q7d QAZ QmD QaK Qsb QQ Qab Qai QJ Qao4 Qbj4 QbgN Q8V QzO Qamy QIz Qaa QN QG Qv7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yidf input ctxt s0 k lower(a u e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->
w2n rec+104<=w2n ev ->YHD d e ev rec ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) ->
(forall w last v,reached Yz a Yhr w ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
YXR a last ev rec tail) ->
YfIU a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap(_ & _ & Setup)Journal Sender Child
en t r At Run Flow Cells Words Index Pass.
destruct(YVX d e en(proj1 Me)At)as(pre & Exec & Eq).
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
assert(Init:YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(YdpB input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)
as[(_ & Q & _ & _ & Pack)|(h & z & w & last & v & V & Live & Zframe & Rest & Call & Iw & Test & Exit & Cases)].
{ left;exact(conj Q Pack). }
assert(F:Yp7 r).
{ destruct Cases as[(_ & Ret)|(_ & Err)];[left;eexists;exact Ret|now right]. }
pose proof(YaYM input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as Launch.
right;split.
- destruct Cases as[(_ & Ret)|(_ & Err)];auto.
- refine(YcMW a last t ev rec tail Exit(Child w last v
(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))Iw Launch Test _)).
destruct Cases as[(-> & _)|(-> & Err)];auto.
Qed.
End QbT4.

Module QcLA.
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
Import QeD QY QAZ QeJ QmD QaK QbQ Qaj Qte QQ QbS Qab Qai QJ Qac QbT4 QbKN QbgN Q8V QzO QaNA Qamy QIz QeX Qaa QN QG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YigO root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
(forall d e,reached Yz a(Ye1 d)e ->Yl e=Yl a ->
forall w last v,reached Yz a Yhr w ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
YXR a last ev rec tail) ->
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(YihB root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj2(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(Yifp root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r
Nest X Arena Chain Me Flow _).
exact(Yidf input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder
D U P Site At Body Low Me Gap Ctx Journal Sender(Child d e At Eq)).
Qed.
End QcLA.

Module Qbxt.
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
Import QzY QK8 QeD QAs QeH QY QU QMa QaL0 QAZ QeJ QmD QaK QbQ Qaj Qte QQ QbS Qab Qai QJ Qac QTf QbgN QaSJ Q8V QcLA QzO Qamy QIz QeX Qaa QN QkW QG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yijw root stack tail l input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
YXR a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal(Bank & Quiet & Words & Ix & Pack)Launch Run.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YTq w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:YaHQ w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:Yawb w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(YdAr input ctxt s0 k lower a u w last e ev rec ex
D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(Ya48 msg w last ex(proj1 Mw)Seed Run)as(s & z & (_ & Kind & Name) & At & Frame & Pre & Data).
destruct(Ync w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts & Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(YbE3 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_ & _ & _ & _ & _ & High).
destruct(YeK w ev rec(proj1(proj1 Bank)))as(q & Q & Low & Cap).
rewrite Sp in Q;injection Q as <-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(Yamy a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(YdpG a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(YhT a w last _ _ _ _ _ _ Pack _).
refine(YhT w s last _ _ _ _ _ _(YnN w s _ _ _ _ _ _ Frame)_).
refine(YhT s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(YaoI z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.

Lemma YigM root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
(forall d e,reached Yz a(Ye1 d)e ->Yl e=Yl a ->
forall w last,reached Yz a Yhr w ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(None,last) ->
YXR a last ev rec tail) ->
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(YigO root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run[->|(ex & ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(Yijw root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex
D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End Qbxt.

Module Qbcs.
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
Import QhC QzY QaDC QK8 QeD QeH QY Qgg QU Qap4 QMa QAZ QeJ QmD QaK QZ Qap QbQ Qaj Qsb QvG Qte QQ QbS QaVw Qab Qai QBe QJ Qac QTf QbgN QauM QaSJ Q8V Qbxt QzO QaTX Qamy QIz QeX Qaa QN QkW QG QQG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yelq input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yu0 w msg ->evaluate(Yhr,w)=(None,mid) ->
exists child z last rv,reached Yz a YfJ z /\
YVe z ev rec child(n2w 2) /\YiE z(strlit "csnap"::Yfw) /\
Y7 z /\YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z /\
Yu0 z msg /\evaluate(YfJ,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal(Bank & Quiet & Words & Ix & Pack)Launch Run.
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
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ pose proof(proj1(YUr input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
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

Lemma YigN root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
(forall d e,reached Yz a(Ye1 d)e ->Yl e=Yl a ->
forall z child last rv,reached Yz a YfJ z ->
YVe z ev rec child(n2w 2) ->YiE z(strlit "csnap"::Yfw) ->
Y7 z ->YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
Yu0 z msg ->evaluate(YfJ,z)=(Some(panSem.Return rv),last) ->
YXR a last ev rec tail) ->
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(YigM root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yelq input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Journal Live Launch Run)
as(child & z & last & rv & Vis & Bind & Keys & Ga & Lz & Seed & Test & Exit).
exact(YcMW a last mid ev rec tail Exit
(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End Qbcs.

Module QbHy.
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
Import QIQ QhC QS8 QE0 Qa4t Qbuq QVv QMx QeD QAs Qb9 Quw Qas QY QT Qdd Qcr Qc5 Qj7 QZ Qap QaE Qaj QbK QQ QbZ Qab Qai QC6 Qaf QJ Qac Qaa QN QdY QG QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:Qas.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma Ykyp input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
Yrk pre entry bs tx msg fence first ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first recipient ->
Ready final /\Yrk pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YeEs pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YNk pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YD p child)by(change(YD(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yb2 entry p _ _ _ _ _ _(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yajf input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(Ypv pre entry p _ _ _ _ _ Prior(Yu6 entry p _ _ _ _ _ E))as Initial.
pose proof(YcVS input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YeEo pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _
(YcVK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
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
split.
2:exact(Ypv pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.

Section Start.
Context(bs pl rows n bo arr tx log:word 64).
Context(builder:Qas.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Lemma Yijd input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first recipient ->
Yrk entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:YmC entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold YfO;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(Ykyp entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out
D U P R(Yu6 entry entry _ _ _ _ _ eq_refl)Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh(conj Init Id)J From To A C)).
Qed.
End Start.
End QbHy.

Module QWM.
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
Import QcaI Qct3 QY Qgg QT Qa2 QU QcW QQ Qmn QBe QJ Qac Qag Qmh QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ybp0 {F} root(start z t:state 64 F)m ev rec ret:
mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->
YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start YfJ z ->evaluate(YfJ,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(Yh guestFn_frame_open)en /\Yl en=Yl z /\
Ya en(strlit "msg")m /\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\Yiq entry cr ev rec(n2w 2)m /\
(forall a,~YHY cr a ->memory entry a=memory opened a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(YdpE root start z t m ret(proj1 M)Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y09 en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(Ycnr en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YP _ _ _ _ Open Me)).
assert(Sr:YiE ready(strlit "csnap"::Yfw))by(unfold YiE,Ya;rewrite L;exact Sc).
destruct(YfKT root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)
as(entry & final & out & Site & Mp & Ge & Sp & O & S & A & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold Yiq.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End QWM.

Module QblZ.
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
Import QzY QSu QSv QE0 Qax5 QakG QeD QAs Qb9 QeH QY Qgg QU QMa Qan QaK QZ QbF Qap Qbg Qaj QQ QbZ Qab Qai QBe QJ Qac QTf Q8V QbHy QWM QIz Qaa QN Qaq QkW QG QQG Qad Qbl Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yelr input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached Yz a YfJ z ->
YVe z ev rec m(n2w 2) ->YiE z(strlit "csnap"::Yfw) ->
Y7 z ->YrK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
Yu0 z msg ->evaluate(YfJ,z)=(Some(panSem.Return v),last) ->
Yrk z last bs tx msg fence first /\
(forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach(_ & Ez & Cz & Cm & Kind)Sc Arena(Bank & _ & _ & Ix & _)Launch Eval.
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
split.
2:{ assert(Mode:YxK entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YaJL input ctxt s0 k lower entry final child cr m out
D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_ & _ & Keep & _).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,Yq in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
pose proof(Yijd bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
refine(Ypv z entry last _ _ _ _ _ _(Ypv entry final last _ _ _ _ _ Final(YaoI final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(Ya1 z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len Part)as(_ & _ & Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YA in Cell;lia.
- rewrite Dl,Df,(YbN _ _ _ _ At);exact(YbN _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End QblZ.

Module Qclu.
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
Import QOF QeD QaEf QY QeJ QmD QaK QZ QbQ Qte QbS Qai QJ Qac QbgN Qbcs QblZ QzO Qamy QeX QN QG Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YfKp root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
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
Y5O op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
refine(YigN root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq z child last rv Reach Bind Sc ArenaZ Live Launch Call.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Yelr input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv
D U P Site Body Low Fr Gap Journal Reach Bind Sc ArenaZ Live Launch Call)as(Move & Above).
destruct Live as(_ & Cells & _ & _ & Pass).
destruct(YdpG a z ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells Pass)
as((Heap & (lbl & Place & Slot)) & Keep).
refine(conj(conj _(ex_intro _ lbl _))_).
- destruct Chain as(owns & R & Chain).
intros p r I b len Seg q Q.
destruct(Chain p r I b len Seg)as(Own & Floor).
rewrite(proj2(Move owns(proj1(Pass owns R)))b len Own Floor q Q).
exact(Heap p r I b len Seg q Q).
- assert(Same:forall i,i<280 ->Yj last ev i=Yj z ev i).
{ intros i Hi;apply Above.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YBC;rewrite !Same by lia;exact Place|now rewrite Same by lia].
- destruct Arena as(hp & fp & sp & (Hp & _) & _ & Hi & _).
intros q Own High.
destruct(Y4g a root stack ev rec tail l hp q Nest X Hp Hi Own High)as(Cls & _).
rewrite(Above q(proj1(proj2(proj2 Cls))));exact(Keep q Own High).
Qed.
End Qclu.

Module Qa7g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qmp QvZ Qkm Qho QeD Qb9 QdA QaCr QeJ QcK QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ QbE Qa5 QaQ QbS QiT QlB Qai QaH QcO QJ Qac Qclu Qamy Qlc Qgd Qot QuO QkL Qlr QeX Qaa QnA QaR QN QG Qay Qet QpW Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Definition YcuD(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->Live x ->Aux x ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a b ->List.In(w2n b)Yfi ->(w2n b=240 \/w2n b=245) ->Y7 a ->
forall ev rec tail root stack l,YaK x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack((ev,rec)::tail) ->Yab x ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Y5O(w2n b)Yz a a ev rec tail.

Lemma YeQO input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->Ymi start lower ->YzN start lower ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns /\YiM head msg owns) ->
YcuD start head lower bs tx msg fence first Live(fun x=>Ym4 bs tx msg fence first x /\Yob head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx(Keys & Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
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
destruct Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(CallerLinks bs tx Bs Ts)as(Fields & Rows & _).
refine(YfKp root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder(w2n op)
D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(YAn(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
pose proof(YaGn input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op
AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(Yn _ _ _ _ _ _ Site Hit)Eq))).
- rewrite !Ybo;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c & cr & r & t & _ & _ & _ & _ & _ & (floor & Access) & L & H).
intros h Ptr.
destruct(Yxf a bs tx h msg fence first owns c floor r t(Ya1 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)
as(A & _ & _ & _ & Ra & _).
exists r;split;[rewrite A,L;apply Ybo|exact Ra].
Qed.
End Qa7g.

Module Qbl0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qho QdA QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ QbE Qa5 QbS QiT QaH QcO QJ Qamy QeX QN QG Qay Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Definition Yc0U(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->Live x ->Aux x ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a b ->List.In(w2n b)Yfi ->(w2n b=241 \/w2n b=242) ->Y7 a ->
forall ev rec tail root stack l,YaK x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack((ev,rec)::tail) ->Yab x ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Y5O(w2n b)Yz a a ev rec tail.
End Qbl0.

Module QbuJ.
Import Qbr QK8.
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
Import QY QT Qb8 QaK Qap QbV QaWi Qgx QbQ Qaj QaV QpV QQ QbZ QjR Qbp Qab Qai Qao QJ Qbv Qac Qag QbAk QaCR QbuH QaS QkZ QeX QjA Qaa QaR QN Qaq QG Qet Qaw Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yknk input ctxt s0 k lower(a u h y:S)f ev rec result bs tx msg fence first owns(q:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
reached Yz a(Yh f)h ->Yl h=Yl a ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
YZ a bs tx msg fence first owns ->
w2n bs<=w2n q ->YaG(w2n q+8)(globals a) ->
(forall pre rr,evaluate(YdN(Yh f),h)=(rr,pre) ->
YaU rr ->launch_cell h ev rec q 0 pre) ->
evaluate(Yh f,h)=(result,y) ->Yaf result ->
memory y q=memory a q.
Proof.
intros D start U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R Floor Alloc Writer Run Good.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(path_mapped _ _ _ _ Ma Hit)as Mh.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaL in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
assert(Loc:YPq ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);destruct Alloc as(hp & _ & Bound & Hi).
change(w2n Yy)with scratchStart in Hi;lia. }
enough(Keep:Yj y q 0=Yj h q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep;exact Keep. }
refine(YdOu q 0 start h y f ev rec result Kind(proj1 M)
(Yn _ _ _ _ _ _ Site Hit)Mh Fr Gap Loc Writer(Yei a h ev rec MG Ex)
(Yej a h ev MG Pb)Ah Run Good _).
intros en mid flag Inner Live Quiet Eval Flow.
pose proof(Yn _ _ _ _ _ _ Hit Inner)as At.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YcnV q 0 en mid h ev rec flag Me Fr Loc Gap Live Eval Flow).
intros ->.
destruct(proj2(generic_publication_records input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Eval))Eval))
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & Words & _).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ f(ex_intro _ h(conj Kind(conj Hit Inner))))bs tx msg fence first owns R q Floor Alloc).
Qed.

Lemma Yknj input ctxt s0 k lower(a u:S)op ev rec tail bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
let body:=Yh(Yaz op)in
(forall h,reached Yz a body h ->Yl h=Yl a ->
forall site name args,Ydv YhZ name=true ->name<>strlit "extend_memory" ->YJ site name args ->
YcC(YdN body)h(rjbL h ev rec)site name args) ->
(forall h,reached Yz a body h ->Yl h=Yl a ->
forall pre rr,evaluate(YdN body,h)=(rr,pre) ->YaU rr ->
Ykz a pre bs tx msg fence first(fun b len=>exists p z,List.In(p,z)((ev,rec)::tail) /\Yef a p b len)) ->
forall h y r,reached Yz a body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yef a p b len ->
forall q,YA b len q ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Pb Arena(owns & R & Chain)body Bank Heap h y r Hit Eq Run Flow p z InP b len Seg q InQ.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
destruct(Chain p z InP b len Seg)as(Own & Floor).
pose proof R as(hp & _ & _ & _ & Hp & _ & Lim & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo & Hi).
assert(Through:YaG(w2n q+8)(globals a))by(exists hp;split;[exact Hp|lia]).
refine(Yknk input ctxt s0 k lower a u h y _ ev rec r bs tx msg fence first owns q
D U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R ltac:(lia)Through _ Run _).
- intros pre rr Pre FlowP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx a)as MG.
split.
+ refine(YbtW start h pre h _ ev rec rr Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)
Fr Gap(Bank h Hit Eq)_ Pre FlowP).
refine(conj(conj(Yei a h ev rec MG Ex)(fun _ _=>eq_refl))
(conj(Yej a h ev MG Pb)_)).
unfold Y7,YaL in *;rewrite(f_equal snd MG:globals h=globals a);exact Arena.
+ unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj2(Heap h Hit Eq pre rr Pre FlowP owns R)b len q Own
(ex_intro _ p(ex_intro _ z(conj InP Seg)))Floor InQ).
- destruct Flow as[(v & ->)|(err & ->)];[exact Logic.I|reflexivity].
Qed.
End QbuJ.

Module QbZa.
Import QaV.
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
Import QT QGP Qm7 Qcb3 QaK Qap Qbu Qaj Qag0 QWa QpV QsK QQ Qab Qai Qa8I Qao QJ Qbv Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YgML input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
YaT2(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL o ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YeFk input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YduC input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YeSV input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YaQr en z ex C Body).
Qed.
End QbZa.

Module Qb4H.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QIX QaB QY QT QU QE7 QcK Qap QaV Qj9 Qsb QsK QQ Qbp Qab Qbq Qao QJ Qac QbA Qbs QN Qar QcZ Qhz Qad Qam Qcd Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YlJk {F}(s t o:state 64 F)ev rec r hp addr ret:
YG ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps)Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(YcfI en fin hp r addr(n2w 1)rv(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YcFh {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YlJk(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qb4H.

Module Qa3j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcj QT Qpd Qkb Qadb QSQ Qb8 QaK Qap QbV QCX QaV QZh Qte QpV QsK QQ QbZ QjR Qai Qao QJ Qac Qag QbZa Qb4H QkZ Qaa QaG QN QG QKi QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ybed input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yi7 op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
forall x p ls rt r z,reached(YdN(Yh f0))e site x ->rjbL x ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YdN(Yh f0))e site x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yaq0 a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(YalJ input ctxt s0 k lower a u e x0 ev rec Yhe _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YcFh _ e x0 ev rec site args M Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor & Order & Ix & Handles).
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
refine(YgML input ctxt s0 k lower a u e x0 ev rec Yhe _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(YbFZ input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgN Yhe _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qa3j.

Module QcLB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh QDj QaAo Qom QY QT Qkb Qel QhS QZ Qap QbV QbQ Qxp QaV QhE Qbr QQ QjR QjM Qab Qao QJ Qbv Qac Qag QadX QkZ QN QG Qet Qam Qaw.
Import Qbj3 QK8 QaKi QblO QaeS QPW QWK QaEJ Qa7 Qb8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ylad(start s h pre:S)f0 ev rec r bs tx msg fence first sel:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yab s ev ->Y7 s ->
let Layout:=fun y=>Ykz s y bs tx msg fence first sel in
(forall site name args,Ydv YhZ name=true ->name<>strlit "extend_memory" ->YJ site name args ->
forall x p ls rt out z,reached(YdN(Yh f0))h site x ->
YahI s ev rec(ev+n2w 112)%w x ->Layout x ->
QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->
YahI s ev rec(ev+n2w 112)%w z /\Layout z) ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:Y7 h).
{ unfold Y7,YaL in *;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qkh.YeG s y ev ev ev ev ev).
{ intros y owns(_ & _ & _ & _ & _ & _ & _ & Bad & _);lia. }
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa7.Ydg in EqAddr;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(YhT s x z _ _ _ _ _ sel Lx
(Yad3 x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YcBg s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_ & Watch) & Lx) & B & A)Enter Eval Good.
assert(Keep:YahI s ev rec a z /\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgN Yhe _ _ _ _ _ _ _ _ Site At Here)as(site' & Root & H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YaG5 start x z s site' ev rec args p ls rt out a(proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(YhT s x z _ _ _ _ _ sel Lx(Ya5K sel start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(YnN s h _ _ _ _ _ sel Eq))
(conj(Yej s h ev MG Buf)Ah)).
Qed.
End QcLB.

Module QcLC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qkh Qaa3 QDM Qas QT QU Qb8 Qa4g Qape Qan Qaj QaD Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import QbeR Qc3p QK8 Qaw7 QNr QN1.
Import QaVr.
Theorem YeXx sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Ykz ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(YJd true ex en tx target eq_refl A)(YCK ex en bs target eq_refl B)). }


destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YaWC sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(YhT ex en z _ _ _ _ _ sel(YnN ex en _ _ _ _ _ _ eq_refl)CacheZ)as PostZ.
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Y1E ex last1 ef bs tx msg fence first sel Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(Yggt sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
pose proof(YhT ex en2 z2 _ _ _ _ _ sel(Y1E ex z en2 _ _ _ _ _ sel eq_refl PostZ)Keep)as Cache2.
apply(Y1E ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Y1E ex u2 last2 bs tx msg fence first sel Final(Y1E ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End QcLC.

Module Qakm.
Import QkW.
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
Import QbpH QaaU Qas QY QT QU QGP Qcb3 Qan QZ Qap Qaj Qhk QZh Qsb Qadp Qag0 QpV QKZ QQ QbZ Qa6 Qab Qai QJ QeR QfY QxF Qaa QaG QN QG.
Import QcLC QK8 QblO QaKi QPW Qwh QaD QrT Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Theorem YgOH sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yiu)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yiu,ex)=(Some(panSem.Return v),ef) ->
Ykz ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(YZ4 ex ef v(fun y=>rjbL o ev rec y /\Ykz ex y bs tx msg fence first sel)Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx & Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
refine(YhT ex x y _ _ _ _ _ sel Fx(Yad3 x y _ _ _ _ _ sel(refund_memory x y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx & Fx);split;[exact(YcnA x y o ev rec Fe Gap Step Bx)|].
exact(YhT ex x y _ _ _ _ _ sel Fx(YeEd sel x y bs tx msg fence first Step)). }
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
destruct(Yb2z input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(YoF o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdD ex en _ _ eq_refl Idx)Order eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{ refine(YhT ex en z _ _ _ _ _ sel(YnN ex en _ _ _ _ _ sel eq_refl)_).
exact(YeXx sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YiI ex en _ _ eq_refl Cache)
(YdD ex en _ _ eq_refl Idx)Order eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body). }
exact(conj W(conj Buf(Yae7 input ctxt s0 k lower en z ec _ D U P Re YbF1 YbF0 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qakm.

Module Qcwo.
Import QaV.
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
Import QT QGP Qm7 Qcb3 QaK Qap Qbu Qaj Qag0 QWa QpV QsK QQ Qab Qai Qa8I Qao QJ Qbv Qaa QN QG Qam.
Import QWe QK8 QcLC Qakm Qaz QaD Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YgMH sel input ctxt s0 k lower(a u e o:S)ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Ykz x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(target & Floor & Order & (RM & Cache & Idx) & Addr & Key).
refine(YhT x en z _ _ _ _ _ sel(YnN x en _ _ _ _ _ _ eq_refl)_).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YeXx sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor RM Cache Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YgOH sel input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Cache Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YaQr en z ex C Body).
Qed.
End Qcwo.

Module QbiA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qatm QH1 Qas Qpd QU QXl Q4j QGP Qbd QSQ Qap Qbi QQ Qab Q1s Q7D QJ Qac Qag QbA Q9n QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Key.
Context(ev rec root bs pl rows n bo arr tx log:word 64) (builder:builder_region) (msg fence first:word 64).
Local Abbreviation LiveAt:=(fun t:S=>YfD t ev rec root bs pl rows n bo arr tx log builder msg fence first).
Hypotheses(Fr:YG ev)(Root:YG root)(Geo:root=ev \/w2n ev+280<=w2n root).
Lemma YioA(g x:S)val:LiveAt g ->
mapped g ->Yabg g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->
reached YRL g delegated_warm x ->exists key,Ya x(strlit "code_address")key /\Ywu x(Y8(memory x)ev 168)key.
Proof.
intros Live M Priced Dl Project At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold YRL in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other & ->)|(key & fee & R & Rel)];
[injection Eq as <-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as <-]
end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_ & Run).

destruct(YbXt g x ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Rel Run)as(_ & K & Loc).
exists key;split;[|exact K];unfold Ya;rewrite Loc;exact Word.
Qed.

Lemma Yioh suffix(mid x:S)val:LiveAt mid ->
YbbI suffix=true ->suffix<>delegated_warm ->mapped mid ->Yabg mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price suffix)mid delegated_warm x ->exists key,Ya x(strlit "code_address")key /\Ywu x(Y8(memory x)ev 168)key.
Proof.
intros Live Checked Ne M Placed Dl At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(YioA g x val(Ynw mid g ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)M(YTC mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply YaS.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>pose proof(YP _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Yako _ _ _ _ Checked Mu R eq_refl)as(Bad & _).
exact(False_rect _(Ne(eq_sym Bad))).
Qed.

End Key.
Lemma YdNn suffix main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
YbbI suffix=true ->suffix<>delegated_warm ->
mapped start ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM main start P ->
reached main start(price_and_warm name suffix)s ->P s ->
reached(price_and_warm name suffix)s delegated_warm x ->
exists key,Ya x(strlit "code_address")key /\Ywu x(Y8(memory x)ev 168)key.
Proof.
intros Checked Ne M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(Yako _ _ _ _(proj1(YauH 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(Ya3E en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
pose proof(YaUD en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Post;
refine(Yioh ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo suffix mid x rv(Same z mid eq_refl Post)Checked Ne(YP _ _ _ _ Call Ms)(YTC z mid ev rv eq_refl Placed)_ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbiA.

Module QcLD.
Import QH1.
Import Qatm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb4b QK8 Qalb QUK QauI QanJ Qcj QT Qpd QayC QXl QSQ Qawv Qb8 QaK Qap QaV QsK QQ QjR QEI Qamd Qab Qan0 Qao QJ Qac QbiA QkZ QaG QN Qy8 Qam QKi QS2 Qact Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem YkoA sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Ykz x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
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
End QcLD.

Module Qclv.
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

Import QK8 Qcj QY QT Qkb Qadb Qb8 QaK QZ Qap QCX Qgx QbQ Qaj QaD Qask Qbr Qte QpV QQ QbZ Qab Qai QJ Qac Qag Qa3j QcLB Qcwo QcLD QkZ Qaa QaG QN QG Qaz QKi QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Ykoa sel input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->Ykz a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yi7 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(Ylad start a h pre _ ev rec r bs tx msg fence first sel Kind M Root Eq Fr Gap Ex Pb Arena _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx & Bank & Cell) & Bx & Ax)Lx Enter Eval Good.
assert(Above:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(Ybed input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ Above)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
refine(YhT a x z _ _ _ _ _ sel Lx _).
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YkoA sel a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter out z Eval Good). }
destruct Lay as(Floor & Order & Ind & Handles).
pose proof(YUB f W Ne Nw)as Ty.
refine(YgMH sel input ctxt s0 k lower a u h x ev rec Yhe _ site f args bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Here Ty _ x p ls rt out z At Ix Enter Eval Good).
intros y py ly rty AtY EntY.
assert(J:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite <-Lf in AtY,Root,Cbk.
refine(YajE input ctxt s0 k lower op h y ev rec bs pl rows n bo arr tx log builder msg fence first site f args py ly rty
D U P Lop Mh Fr Floor Order J Cbk Root AtY _ Ty Here EntY).
rewrite <-Lf in Hit.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit AtY Here)as(q' & Reach & _).
destruct(evaluate(q',y))as[rr zz]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qclv.

Module QbDP.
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

Import Qcj QY QT Qb8 QaK QZ Qap Qgx QbQ Qaj Qask Qbr Qte QpV QQ Qab Qai QJ Qac QadX Qa3j Qbj3 QkZ Qaa QaG QN QG QKi Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YeVe input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
forall h,reached Yz a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->YMA a pre ev.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yi7 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y5H input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(Yk9M start a h pre _ ev r Kind M Root Eq Pb Arena _ Run Flow).
intros rec' q _ _(_ & _ & Above & _)_ C site f args W Ne Here x p ls rt out z At
((Sx & Bank & Cell) & Bx & Ax)Enter Eval Good.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 C))))as R'.
rewrite R in R';injection R' as <-.
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(Ybed input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz & _) & Bz & Az) & Keep).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep q Above)Cell)]].
assert(B:forall i,i=8 \/ i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
Qed.
End QbDP.

Module Qa7h.
Import Qclv QiD QlB QfY QK8.
Import QbuJ QbDP QeX.
Import QadX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QvZ BBCopy Qho QdA QeJ QaK Qdi Qa1 Qbj Qca Qak QbQ QaN QNK Qc6 QbE Qa5 QaQ QbS QiT Qai QaH QcO QJ Qamy Qbbe QN QG Qay Qet QpW Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Definition Yc0V(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->Live x ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a b ->List.In(w2n b)Yfi ->(w2n b=244 \/w2n b=250) ->Y7 a ->
forall ev rec tail root stack l,xinv ev rec tail l a ->
nested_frames root stack((ev,rec)::tail) ->Yab x ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Y5O(w2n b)Yz a a ev rec tail.

Lemma YeRc input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
YlD bs pl rows n bo arr tx log builder msg fence first(dec_clock x) /\Yqc(dec_clock x)) ->
Yc0V start head lower bs tx msg fence first Live.
Proof.
intros D start U P RootAt x y j Past On Run Next Cut Lx Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l X Nest Buf Chain.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
pose proof(Yej x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx)as(AW & Core).
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YknI tail input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 _).
intros Room Writers.
refine(YknH input ctxt s0 k lower a u(w2n op)ev rec root stack tail l
D U P Site Body Low Lop Nest X Arena Room _).
split.
- exact(YeVe input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
- exact(Yknj input ctxt s0 k lower a u(w2n op)ev rec tail bs tx msg fence first
D U P Site Body Low Lop Fr Gap Ex Pb Arena Chain Writers
(Ykoa _ input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)).
Qed.
End Qa7h.

Module Qa3k.
Import QtF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qgj BBCopy Qho QdA Qau Qb8 QaK Qdi Qa1 Qbj Q37 Qca Qak Qcc QbQ Qaj Qj9 QuX QbE Qa5 QQ QaQ QbS QiT Qai QaH QcO Qaf Qao QJ QtC QvQ Qgd Qaa QN QG Qay Qwz Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Definition YcuH(start head:state 64 HostMemory.HostMemory)lower:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a b ->List.In(w2n b)Yfi ->List.In(w2n b)Ynv ->Y7 a ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw x ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab x ev ->
YbL start y /\(qbb a ev rec u \/YS7 start a a u ev rec tail lower).

Lemma YgyL input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->
YbME start lower ->YbCG start lower /\payment_rejected start lower ->YcuH start head lower.
Proof.
intros D start U P At Launch(Disp & Reject)x y j Past On Run Next Cut Bank W pc u b a Pc Site Fetch Body NC End No Writer I Arena ev rec tail root stack Chain L Nest Buf.
pose proof(YAn(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[INo _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y7L(w2n fp)(globals(Ybj(Ya2(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(Ya2(dec_clock x))pc)p s ->
YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start s p lower M(Yad _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Ybd4 _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
split;[exact(Disp head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)|].
destruct(classic(YbvV a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(Yei x a ev rec eq_refl L)Buf Fr Gap). }
destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\YdU(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
rewrite <-Q in I;cbn in I;do 6(destruct I as[I|I];[discriminate I|]);exact I. }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yei x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published & Kind)];[now left|now right].
Qed.
End Qa3k.

Module QaX6.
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
Import Qma Qkh QaDB QatA Qax2 Qgw Qia QeJ QoU QZ Qap Qcc QaE Qj9 QuX QbS QqM Qkv Qt3 Qac Q3O QV4 QqV Qmz QGU QN Qbh Qjp QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YdC7(start s t:S)lower ev rec tail root stack(Q:word 64->N->Prop):
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC s ev rec tail ->YtQ s ->YLx s Q ->
(qbb s ev rec t \/YS7 start s s t ev rec tail lower) ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YD t ev ->~YGE t) ->
YtQ t /\YLx t Q.
Proof.
intros C N(Act & Full & _)Old Seg Route Cells Fresh.
assert(Obs:YdV s t ev rec)by(destruct Route as[((St & H) & _)|(H & _)];exact H).
destruct(YaJ _ _ _ N)as(((Low & Roof & Room) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fr:YG ev)by exact(conj Low(conj Roof Room)).
assert(Back:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcJ t p b len ->YcJ s p b len).
{ intros p r[Pair|I].
- injection Pair as <- <-;exact(Y6a s t ev rec Fr Act Cells).
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fp).
exact(YZX s t ev p r High Fp Above(Full p r I)). }
assert(Prior:packet_order t((ev,rec)::tail)).
{ refine(YdKC s t _(Old ev rec tail C)_ Back).
intros p r[Pair|I].
- injection Pair as <- <-.
exact(YcHs s(set_globals(globals s)t)ev rec(proj1 C)(proj1 C)Fr Act Cells).
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fp).
exact(Yeaz s t ev p r High Fp Above(Full p r I)). }
assert(P:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcJ t p b len ->Q b len).
{ intros p r I b len Item;exact(Seg ev rec tail C p r I b len(Back p r I b len Item)). }
enough(Both:forall e top rest,YaK t e top rest ->packet_order t((e,top)::rest) /\
forall p r,List.In(p,r)((e,top)::rest) ->forall b len,YcJ t p b len ->Q b len).
{ split;intros e top rest K;[exact(proj1(Both e top rest K))|exact(proj2(Both e top rest K))]. }
intros e top rest(E & R & Chain).
destruct Route as[((((Et & Ct & _) & _) & _) & _) | (_ & _ & _ & child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
exact(conj Prior P).
- assert(Diff:~YD t ev).
{ unfold YD in *;intro A;rewrite Et in A;injection A as <-;lia. }
assert(Empty:forall b len,~YcJ t child b len).
{ intros b len A;apply(Fresh Diff);exists child;split;[exact Et|left;exists b,len;exact A]. }
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as <-.
split.
+ split;[|split;[exact Prior|intros b len A;exfalso;exact(Empty b len A)]].
intros l d A B K;apply(Fresh Diff);exists child;split;[exact Et|right;exists l,d;auto].
+ intros p r[Pair|I];[injection Pair as <- <-;intros b len A;exfalso;exact(Empty b len A)|exact(P p r I)].
Qed.

Lemma Yjp0(start x a u y:S)lower root stack ev rec tail l bs tx msg fence first:
Yl a=Yl x ->Yl y=Yl u ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
YeG a u bs tx msg fence first ->
(qbb a ev rec u \/YS7 start a a u ev rec tail lower) ->
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~YD u ev ->~YGE u) ->
YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.
Proof.
intros Begin End Chain Nest(_ & Pack & _)Floor Own Order Move Route Cells Fresh.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yim x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YLx a Q ->YtQ u /\YLx u Q).
{ intros Q Old;exact(YdC7 start a u lower ev rec tail root stack Q C Nest Pack
(YD6 x a Begin Order)Old Route Cells Fresh). }
destruct(Carry(Yaup msg)(YxI x a msg Begin Floor))as(O & F).
split;[exact(YxI u y msg End F)|].
split;[|exact(YD6 u y End O)].
exact(Yz0 u y bs tx msg fence first End
(YeOZ a u bs tx msg fence first(Yz0 x a bs tx msg fence first Begin Own)
Move(fun Q Old=>proj2(Carry Q Old)))).
Qed.
End QaX6.

Module QatZ.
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
Import QaA Qbb Qcq QdL Qa9 Qbf QaG QmP QaR Qad Qbm QaT Qae.
Open Scope N_scope.

Import alignment.

 
Definition Yam6(owns:word 64->N->Prop) (hp stop b:word 64) (len:N):=
owns b len \/(w2n hp<=w2n b /\24<=len /\w2n b+len<=w2n stop).

Theorem Ye0l {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YZ t bs tx msg fence first(Yam6 owns hp stop).
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split.
-- assert(Post:YcS t stop owns((old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto. }
split;[|exact(proj2 Post)].
intros r I;destruct(proj1 Post r I)as(Ready & Apart).
split;[exact Ready|].
intros b len c k[Before|(Low & _)]Seg.
++ exact(Apart b len c k Before Seg).
++ right;pose proof(YOw s hp r c k(proj1(proj1 Gr r I))Seg);lia.
-- split;[exact Unique|intros b len[O|Fresh]].
++ specialize(Bounds b len O);lia.
++ lia.
Qed.
End QatZ.

Module QaH8.
Import QaR.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qatc Qavd Quj QaJS Qb9 QGm QY Qgw QeJ QcK QaK Qcc QbQ QQ QbS Qab Qkv Qxg QJ Qac Qag QatZ Q3O QV4 Qmz QGU QeX QjA QN QG Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcrI(a u:S)ev rec tail l hp stop root stack(Q:word 64->N->Prop):
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->YdV a u ev rec ->Yo u stop ->
YaIj a u ev rec tail l hp ->Yj a l 16<>panSem.Word(n2w 1) ->
YLx a Q ->YLx u(Yam6 Q hp stop).
Proof.
intros C N(_ & (_ & Tl & _) & _ & L)Obs Ptr
((St & _ & _ & Slot) & Back & top & Top & Origin)Big Old.
unfold Yo in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
refine(YbvF a u ev rec tail root stack _ C N Tl _(proj1 St)Obs _).
- intros e t rest Chain p r I b len Item;left;exact(Old e t rest Chain p r I b len Item).
- intros b len[Del|(l0 & c & S0 & D & Cap & Small & Low & ->)].
+ left;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(or_introl(Back b len Del))).
+ rewrite Slot in S0;injection S0 as <-.
destruct(Origin b c D Cap Small)as[(D0 & C0)|(Floor & Span & _ & [Size|Tiny])];[|right;lia|contradiction].
left;apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists l,c;auto 8.
Qed.

Lemma Yjxs(en u:S)root stack ev rec tail l hp bs tx msg fence first owns:
YaK en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
YtQ en ->YLx en owns ->YZ en bs tx msg fence first owns ->
Yo en hp ->YdV en u ev rec ->YaIj en u ev rec tail l hp ->
YtQ u.
Proof.
intros C N(_ & (_ & Tl & _) & _ & L)Order Prefix
(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Ptr Obs((St & _ & _ & Slot) & Back & top & Top & Origin).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(YdQd en u ev rec tail root stack C N Tl Order(proj1 St)Obs _ _).
- intros Big q d A D Cap;rewrite Slot in A;injection A as <-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Origin d 1 D Cap Small)as[(D0 & C0)|(_ & _ & Size & _)];[exact(Big l d L D0 C0)|lia].
- intros b len[Del|(q & c & S0 & D & Cap & Small & Low & ->)].
+ exact(or_introl(or_introl(Back b len Del))).
+ rewrite Slot in S0;injection S0 as <-.
destruct(Origin b c D Cap Small)as[(D0 & C0)|(Floor & _)].
* left;right;exists l,c;auto 8.
* right;intros p r I a n W.
pose proof(Bounds a n(Prefix ev rec tail C p r(or_intror I)a n W))as B;lia.
Qed.

Theorem YeOU(start en u:S)root stack ev rec tail l op bs tx msg fence first:
mapped start ->reached QG.entry_call start Yz en ->
160<=op<=164 ->eval en Yan=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
YaK en ev rec tail ->Ycn en bs tx msg fence first((ev,rec)::tail) ->
Yab en ev ->Y7 en ->YdU en ->Yjs en bs tx msg fence first ev ->
YSa en ev tail ->Yj en l 16<>panSem.Word(n2w 1) ->
YrE en msg ->Yrv en bs tx msg fence first ->YtQ en ->
evaluate(Yz,en)=(None,u) ->
xinv ev rec tail l u /\YdV en u ev rec /\YrE u msg /\Yrv u bs tx msg fence first /\YtQ u.
Proof.
intros M Site Range Fetch Men N X Chain C Buf Arena Ready Res Tail Big Floor(owns & Rt & Prefix)Order Call.
pose proof Rt as(hp & _ & _ & _ & Ptr & _ & Hi & _ & _ & _ & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_ & Pen & _ & L).
destruct(Yub en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
assert(Origin:YaIj en u ev rec tail l hp).
{ refine(YcrF start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yo x hp)by(change(Yo(Yl x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yj x ev 88=panSem.Word l)by(change(Yj(Yl x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YSa x ev tail)by(change(YSa(Yl x)ev tail);rewrite Eq;exact Tail).
exact(YaoN x ev rec tail l bs tx msg fence first hp more Px Lx
(Ysf en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
pose proof(YaoN en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(Y3N start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as(_ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
destruct(YarU start en u root stack ev rec tail l op _ _ M Site Range Fetch Men N X Buf Arena
(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((_ & Obs) & _).
refine(conj(proj1 Origin)(conj Obs _));split.
- pose proof(YcrI en u ev rec tail l hp stop root stack(Yaup msg)
Chain N X Obs Top Origin Big Floor)as More.
intros e t rest K p r I b len Item.
destruct(More e t rest K p r I b len Item)as[Prev|Fresh];[exact Prev|lia].
- split;[|exact(Yjxs en u root stack ev rec tail l hp bs tx msg fence first owns Chain N X Order Prefix Rt Ptr Obs Origin)].
exists(Yam6 owns hp stop);split.
+ apply(Ye0l en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
+ exact(YcrI en u ev rec tail l hp stop root stack owns Chain N X Obs Top Origin Big Prefix).
Qed.

Theorem Yj1u(start x a u y:S)root stack ev rec tail l bs tx msg fence first(op:word 8):
mapped start ->reached QG.entry_call start Yz a ->
List.In(w2n op)YmA ->eval a Yan=Some(ValWord(w2w op)) ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
xinv ev rec tail l a ->Yab x ev ->Y7 x ->YdU a ->
evaluate(Yz,a)=(None,u) ->
Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.
Proof.
intros M Site Hit Fetch Begin End Time Chain Nest Full Floor Own Order Xa Buf Arena Ready Call.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yim x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yir start x bs tx msg fence first Full Floor Own)as(Res & Logs).
assert(R:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns & Rt & All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yef(Yl x)p b len);rewrite <-Begin;exact Item. }
assert(Ba:Yab a ev)by(change(Yab(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Begin;exact Arena).
pose proof(YD6 x a Begin Order)as Oa.
destruct(YakX a ev rec tail l Oa C Xa)as(Tail & Big).
destruct(YeOU start a u root stack ev rec tail l(w2n op)bs tx msg fence first
M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready
(Ysf x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
Tail Big(YxI x a msg Begin Floor)(Yz0 x a bs tx msg fence first Begin Own)Oa Call)
as(Xu & Obs & NewFloor & NewOwner & Ou).
split.
- refine(YdKI start x y ev rec tail l Full Chain Time _
(Yhz u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(YxI u y msg End NewFloor)(conj(Yz0 u y bs tx msg fence first End NewOwner)(YD6 u y End Ou))).
Qed.
End QaH8.

Module QbiB.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QaDB Qgw QeJ Qcc QbS QqM Qkv Qxg Qac Qag Q3O QV4 Qmz QGU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem Yj1t(start x a u y:S)root stack ev rec tail l bs tx msg fence first:
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
xinv ev rec tail l a ->xinv ev rec tail l u ->YdV a u ev rec ->
YeG a u bs tx msg fence first ->
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Xu Obs Move Keep.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E & R & Ch).
rewrite <-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yim x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YLx a Q ->YLx u Q).
{ intros Q Old.
destruct(YaJ _ _ _ Nest)as((Fe & _) & _).
pose proof Xa as(_ & (Act & Tl & _) & _).
refine(YbvF a u ev rec tail root stack Q C Nest Tl Old(proj1(proj1 Xu))Obs _).
intros b len Item;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len
(Y6a a u ev rec Fe Act Keep b len Item)). }
split.
- refine(YdKI start x y ev rec tail l Full Chain Time _
(Yhz u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- split.
+ exact(YxI u y msg End(Carry(Yaup msg) (YxI x a msg Begin Floor))).
+ split.
* exact(Yz0 u y bs tx msg fence first End
(YeOZ a u bs tx msg fence first(Yz0 x a bs tx msg fence first Begin Own)Move Carry)).
* refine(YD6 u y End _).
destruct(YaJ _ _ _ Nest)as((Fe & _) & _).
pose proof Xa as(_ & (Act & Tl & _) & _).
exact(YdQd a u ev rec tail root stack C Nest Tl(YD6 x a Begin Order)
(proj1(proj1 Xu))Obs(YcHs a u ev rec(proj1 C)(proj1(proj1(proj1 Xu)))Fe Act Keep)
(fun b len Item=>or_introl(Y6a a u ev rec Fe Act Keep b len Item))).
Qed.
End QbiB.

Module Qs3.
Import Qlc.
Import Qan.
Import QiD Qaz Qas.
Import QaRk.
Import QadH QdI QcC.
Import Qa7g.
Import Qbl0.
Import QbuJ QeX QTj.
Import Qb9.
Import QadX Qa7h.
Import Qamy Qkv Qfq.
Import Q59.
Import QaOK Qab.
Import Qa3k QaX6 QaE QatA.
Import QqV.
Import QY.
Import QaH8 Quj QQ Qaw.
Import QiT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qkh Qj2 Qho QjJ QGm QdA Qgw QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ QbE Qa5 QaQ QbS QqM Qxg QaH QcO QJ Qac QiS QV4 QbiB Qmz QGU QTj QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yakw {F}(head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop):=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
lower+1<=clock x ->Live x ->live_history Live head x ->
forall a u(op:word 8),Yl a=Yl x ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->List.In(w2n op)Yfi ->evaluate(Yz,a)=(None,u) ->
lower<=clock u ->YeG a u bs tx msg fence first /\
((w2n op=60 \/List.In(w2n op)YmA) ->YdU a).

 
Import ListNotations.
Definition YaLc(v:N):=List.In v[49;59;60;63;71;84;85;93].

 
Definition YaI3 {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop) (Covered:N->Prop):=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->Live x ->
forall a u(op:word 8),Yl a=Yl x ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YeG a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)YmA) ->YdU a) ->
forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->
YaK x ev rec tail ->YuN start x bs tx msg fence first ->
xinv ev rec tail l a ->Yab x ev ->
Covered(w2n op) ->xinv ev rec tail l u /\YdV a u ev rec /\
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p).

Definition YaxM {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop)pl rows n bo arr log buf:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
YuN start x bs tx msg fence first ->
(forall ev rec tail,YaK x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
Yjs x bs tx msg fence first p) ->
YbM(dec_clock x)y j ->Ybpc x y bs pl rows n bo arr tx log buf msg fence first.

Definition YeO8 {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->
YuN start x bs tx msg fence first ->
(forall ev rec tail,YaK x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
Yjs x bs tx msg fence first p) ->
Aux x ->
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->~(((YjQ op \/w2n op=64) \/w2n op=92) \/Yl4 a(w2n op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
reached driver head Yz a ->lower<=clock u ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a op ->List.In(w2n op)Yfi ->
YeG a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)YmA) ->YdU a) ->
forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->
YaK x ev rec tail ->xinv ev rec tail l a ->Yab x ev ->
YtQ x ->(w2n op=85 ->xinv ev rec tail l u /\YdV a u ev rec /\
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p)) /\
(w2n op=255 ->Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y)).

Lemma YcuM v:List.In v Yfi ->~YaLc v ->
~List.In v YmA ->v<>255 ->List.In v Ynv.
Proof.
intros I Fixed Logs Last.
do 8(destruct I as[Eq|I];[subst v;exfalso;apply Fixed;unfold YaLc;cbn;auto 10|]).
do 5(destruct I as[Eq|I];[subst v;exfalso;apply Logs;cbn;auto 7|]).
do 6(destruct I as[Eq|I];[subst v;cbn;auto 8|]).
destruct I as[Eq|[]];exact(False_rect _(Last(eq_sym Eq))).
Qed.

Theorem Yj1P(start head:S)lower bs tx msg fence first(Live Aux:S->Prop)Covered pl rows n bo arr log buf floor:
(forall x,Aux x ->Ym4 bs tx msg fence first x) ->
YfDR start head lower bs tx msg fence first ->
YcuH start head lower ->Yc0V start head lower bs tx msg fence first Live ->
Yc0U start head lower bs tx msg fence first Live Aux ->
YcuD start head lower bs tx msg fence first Live Aux ->
YaI3 start head lower bs tx msg fence first(fun x=>(Live x /\live_history Live head x) /\Aux x)Covered ->
Yakw head lower bs tx msg fence first Live ->
YaxM start head lower bs tx msg fence first Live pl rows n bo arr log buf ->
YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->
Live x ->YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x) ->
(forall x,Live x ->Yau x) ->
(forall x,QbE.driver_prefix head x ->mapped x) ->
(forall x,QbE.driver_prefix head x ->Ybt x log) ->
mapped start ->base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->
(forall x,QbE.driver_prefix head x ->lower<=clock x ->Y7 x) ->
(forall v,YaLc v ->Covered v \/v=85) ->
YeO8 start head lower bs tx msg fence first Live Aux ->
YdQf start head lower bs tx msg fence first Live Aux.
Proof.
intros Keys Pop Launch Quiet Paid Create Solved Pass Cases Geo Addr Warm Links MapHead Jx M BaseStart SpongeStart Arena Class Store x y j Past On Run Next Lx H Ly Time W Evidence Bank Full Floor Own Order.
destruct(Yir start x bs tx msg fence first Full Floor Own)as(Res & Logs).
pose proof(Cases x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Order Res Logs)as Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
split;[intro Done;exact(Pop x y j Past On Run Next Time Bank Done Full Floor Own Order
(YbV7 start x y j bs pl rows n bo arr tx log buf msg fence first floor
M BaseStart SpongeStart(Jx x Past) (MapHead x Past)Bank Full Own Floor(Warm x Past On ltac:(lia)Lx)Addr(Links x Lx)Geo Run Next Done(Keys x Evidence) (Clean Done)))|].
intros pc u op a Pc Site Fetch Other Call End Here Bound NC EndFull No I.
destruct(Qcy.YeF x On)as(_ & _ & _ & Positive).
destruct(Pass x Past On ltac:(lia)Lx H a u op eq_refl Here Fetch No I Call Bound)as(Move & Copy).
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 Exec)as(E & Cur & _).
assert(C:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l & X) & _).
assert(Xa:xinv ev rec tail l a)by exact(Yhz x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(Store x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Res Logs Evidence
pc u op Pc Site Fetch Other Call End Here Bound NC EndFull No I Move Copy root stack ev rec tail l Nest C Xa Buf Order)as(Write & Destruct).
destruct(classic(YaLc(w2n op)))as[Byte|OtherByte].
2:{ destruct(N.eq_dec(w2n op)255)as[Hit|Other255];[exact(Destruct Hit)|].
destruct(classic(List.In(w2n op)YmA))as[IsLog|Skip].
2:{ pose proof(YcuM _ I OtherByte Skip Other255)as Byte.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill))).
assert(Handlers:Y5O(w2n op)Yz a a ev rec tail).
{
assert(Chain:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns & Rt & Ch).
exists owns;exact(conj(Ya1 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct((N.eqb(w2n op)244 || N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
(Arena x Past ltac:(lia))ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241 || N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[Ynv List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YdJ7(w2n op)Yz a a u ev rec tail l bs tx msg fence first
Ca Xa(Yz0 x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites & Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
(Arena x Past ltac:(lia))ev rec tail root stack C Exec Nest Buf)as(By & Route).
pose proof(YdNW start a u ev rec tail lower
(YP _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
pose proof(Yjp0 start x a u y lower root stack ev rec tail l bs tx msg fence first
eq_refl End C Nest Xa Floor Own Order Move Route Cells Fresh)as Post.
split;[|exact Post].
rewrite EndFull in By,Post|-*.
exact(YjpZ start x u lower root stack ev rec tail pc bs tx msg fence first
(path_mapped _ _ _ _ M Site) (Arena x Past ltac:(lia))Call C Nest Res Move Route By
(proj2(proj2 Post))Cells Fresh Sites). }
exact(Yj1u start x a u y root stack ev rec tail l bs tx msg fence first op
M Site IsLog Fetch eq_refl End ltac:(lia)C Nest Full Floor Own Order Xa Buf(Arena x Past ltac:(lia))
(Copy(or_intror IsLog))Call). }
assert(Ready:xinv ev rec tail l u /\YdV a u ev rec /\
(forall p,YdW a ev p ->scratchStart<=w2n p ->memory u p=memory a p)).
{ destruct(Class _ Byte)as[Hit|Hit85].
2:{
exact(Write Hit85). }
exact(Solved x Past On ltac:(lia) (conj(conj Lx H)Evidence)a u op eq_refl Site Fetch Call Bound Move Copy root stack ev rec tail l Nest C Res Xa Buf Hit). }
destruct Ready as(Xu & Obs & Keep).
exact(Yj1t start x a u y root stack ev rec tail l bs tx msg fence first eq_refl End
ltac:(lia)C Nest Full Floor Own Order Xa Xu Obs Move Keep).
Qed.
End Qs3.

Module Qi0.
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
Import QcH QvN Qb9 Qas QY QuV Qbj Qcc QaD QbE Qa5 Qaoq Qsl Qac Qag Qv0 QgK Qarv Qs3 QZ6 QeX QjA Qk2 QaG Qaq Qar Qad.
Import QiS.
Import QoU.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).

 
Definition YgyR(s:state 64 F)frames lo b len:=
(Ycn s bs tx msg fence first frames /\exists p r,List.In(p,r)frames /\YcJ s p b len) \/
(lo<w2n b+len /\exists ws item,YaA s ws item /\YV item b len).

Definition YYf(s:state 64 F) (frames:list(word 64*word 64)):=
forall ws item,YaA s ws item ->forall p r,List.In(p,r)frames ->
forall base len,YcJ s p base len ->
forall d size,YV item d size ->w2n msg+176<=w2n d ->YS base len d size.

Definition Yfm(s:state 64 F)frames :=
Ykh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
(forall ws item,YaA s ws item ->forall c k,YV item c k ->YS log YH c k) /\
(Ycn s bs tx msg fence first frames ->YYf s frames) /\
exists address lo prior,w2n tx<=lo /\
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\YPF lo prior /\
Yb8w s prior(YgyR s frames lo).

Lemma YiB x y frames:
Yl y=Yl x ->Yfm x frames ->Yfm y frames.
Proof.
intros E((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & State & Floor & Gap).
assert(Mem:memory y=memory x)by exact(f_equal(@memory _ _)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals _ _)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs _ _)E).
assert(B:be y=be x)by exact(f_equal(@be _ _)E).
assert(MG:Yx y=Yx x)by(unfold Yx;now rewrite Mem,Gl).
pose proof(fun w q H=>Yqb y x w q H(eq_sym MG)(eq_sym Dom)(eq_sym B))as Back.
pose proof(Yk0 y x bs tx msg fence first frames(eq_sym Mem)(eq_sym Gl)(eq_sym Dom)(eq_sym B))as R.
assert(Rel:forall p b len,YcJ y p b len ->YcJ x p b len).
{ unfold YcJ,Yef,Yj;now rewrite Mem. }
split.
{ exists ws,item;refine(conj Gaps(conj(YnS _ _ _ _ E Place)(conj(Yqb _ _ _ _ Cache MG Dom B)_))).
exact(Ya1 x y bs tx msg fence first E _ Tables). }
split;[intros w q H;exact(Loc w q(Back w q H))|split].
{ intros C w q H p r I b len L;exact(High(R C)w q(Back w q H)p r I b len(Rel p b len L)). }
exists address,lo,prior;refine((conj Low(conj(YHZ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E State)(conj Floor _)))).
intros h q H Ready Reg b len c k Watch Seg.
assert(Hs:Yo x h)by(unfold Yo;rewrite <-(f_equal(@globals _ _)E:globals y=globals x);exact H).
assert(Rs:Ybb x h q).
{ destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh y x h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl);
[symmetry;exact(f_equal(@memaddrs _ _)E)|symmetry;exact(f_equal(@be _ _)E)|intros;now rewrite Mem]. }
apply(Gap h q Hs Rs Reg b len c k);[|exact Seg].
destruct Watch as[(C & p & r & I & L)|(Above & w & it & K & S)].
- left;split;[exact(R C)|exists p,r;exact(conj I(Rel p b len L))].
- right;split;[exact Above|exists w,it;exact(conj(Back w it K)S)].
Qed.

Theorem Yll0:
w2n log<=w2n tx ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
lower<=clock x ->Live x ->live_history Live head x ->forall ev rec tail,YaK x ev rec tail ->Yfm x((ev,rec)::tail)) ->
YaxM start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros LogTx Heads;split.
- intros x y j Past On Run Next L H Ly Cut Work Bank Full Stack Owner Order(_ & R)Logs Clean
child rec parent prev rest Chain Fp Above Startup Obs P count N Positive.
assert(Time:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(Heads x Past On Time L H child rec _ Chain)as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
pose proof(R child rec _ Chain)as All.
refine(Yb8y x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor _ _).
+ refine(YbxM _ _ _ _ _ _ _ _ All _);intros p I;now right.
+ intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]].
- intros x Past On Time L H Keys Targets a u byte E Visit Fetch Call Low ev rec tail Chain Route.
destruct(YiB x a _ E(Heads x Past On Time L H ev rec tail Chain))as(Owner & Loc & High & Write).
refine(Yd6Z a _ bs pl rows n bo arr tx log buf msg fence first byte Owner Loc _ _ _).
+ intros R w i C p r I b len Rel;exact(High R w i C p r I b len(or_introl Rel)).
+ intro Byte;destruct Route as[(_ & R)|(Wrong & _)];[exact R|lia].
+ intros _;destruct Write as(address & lo & prior & BelowPrior & State & Floor & Gap).
exists address,lo,prior;refine(conj(N.le_trans _ _ _ LogTx BelowPrior)(conj State(conj Floor _))).
intros hp q Hp Ready Reg b len c k Watch Seg;apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(Rsv & p & r & I & Rel)|Cache];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]].
Qed.
End StorageHead.
End Qi0.

Module Qo7.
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
Import alignment.
Import SourceSemantics.
Import extra.
Import QcH Qas QzN Qp7 QaD QbW QgK QZ6 Qi0 QeX QjA Qh6 QaG QmP Qaq Qar Qad Qa4.
Open Scope N_scope.

 
Definition Yo6(hp:word 64)item post :=
forall b len,88<=w2n b ->16<=len ->w2n b+len<=w2n hp ->
(forall c k,YV item c k ->YS b len c k) ->
forall c k,YV post c k ->YS b len c k.

Lemma YHH {F}(s:state 64 F)hp r c k:
Ybb s hp r ->YV r c k ->w2n(Yv r)<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YOw s hp r c k Row Seg)as B.
destruct Row as(Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold YV,YJE,Ytq in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcT,Qar.table_stride in *;nia.
Qed.
End Qo7.

Module QdGa.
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
Import QcH Qos Qf3 Qas QY QzN Qqa QuV QaD Qj8 Qv3 QbW Qi0 QeX QjA Qk2 Qbf QaG Qar Qbo.
Import QoU.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem Yll4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp stop:
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
table_heap_frame s t hp stop ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
(Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) \/
w2n hp<=w2n b) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t next.
Proof.
intros((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
Frame Ws J L C Before After Step.
pose proof Frame as[Ptr Top Al(Mono & Max)Bs Ts Dom Byte Words].
pose proof Cache as(h & H & _ & _ & BaseWs & W).
pose proof(Yc7 s hp h Ptr H)as Same;subst h.
pose proof(Ykw s hp ws item BaseWs W)as Fit.
assert(Live:YaA t ws item).
{ exists stop;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yh4 s t hp stop ws item W Mono Ws Dom Byte).
intros b len a Seg(_ & End);apply Words;specialize(Fit b len Seg);lia. }
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(YsX s t _ _ _ _ _ _ hp stop Tables Frame)))).
destruct Place as(l & u & Min & P).
pose proof P as(tab & b & k & v & c & S & Bound & _).
pose proof W as(_ & (_ & Slot) & _ & Span & _).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrp s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yv item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
exists address,lo,prior;split;[exact Low|split].
{ exact(Yb9z s t hp stop bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first prior R Frame J L C Before After). }
split;[exact Fl|].
intros h r Ht Rt Registered b len c k Alloc Seg.
destruct R as(rn & rows0 & _ & _ & _ & _ & (p & old & fresh & warm & Lay) & _ & Ext & Cover).
pose proof(Yc7 s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(YBL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq & _).
pose proof Rq as(Base & Width & Wide & Contents).
pose proof(Ycu s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybb t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_ & End);apply Words;destruct(Bounds d m A)as(_ & _ & Bound);lia. }
assert(q=r)by exact(Ya6 t stop h q r Ready Rt Eq);subst q.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+ exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+ right;destruct(Bounds c k Seg)as(_ & _ & Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QdGa.

Module QB7.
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
Import Qd6 Qig QcaP Qcto QI4 Qah QaD Qj8 QRg Qer QJ Qi0 QdGa QeX QG.
Import Qma QbGK QLW QbOA Qax2 QbDe QbJ6 Q1l QL4 QY Qgw Qia Qjf Qfq QeJ QaK QZ Qf7 Qcc QaE QQ QbS Qbp QqM QcO Qagj Qcf QauL QGU Qni QjA QN Q8x Qkf Qbh Qjp Qad QnQ Qae.
Import Qt3 QK1 Qjz Qaq QhE.
Import QoU.
Import Q3O QqV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

Local Opaque YvU YcE.

 
Definition YnT(s:S) (frames:list(word 64*word 64))b len:=
exists p r,List.In(p,r)frames /\YcJ s p b len.

Lemma YbDS s ev rec tail:
YaK s ev rec tail ->YLx s(YnT s((ev,rec)::tail)).
Proof.
intros(E & R & Chain)e top rest(E' & R' & Other).
rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(Ylb s ev rec _ Chain _ Other)as Eq;injection Eq as <-.
intros p r I b len Item;exists p,r;auto.
Qed.

Lemma YaMS(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ya0 t ev rec ->YdV s t ev rec ->
YaK t ev rec tail.
Proof.
intros(_ & _ & Chain)N(E & R & _)Obs.
exact(conj E(conj R(Yo4 s t ev rec _ _ Chain
(proj1(Ypi _ _ _ _ _ N))Obs))).
Qed.

Theorem Ylm9 input ctxt s0 k(a out:S)root stack ev rec tail(op:word 8)l bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
Yer a op ->eval a Yan=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(Yz,a)=(None,out) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
YaK a ev rec tail ->YtQ a ->
Yfm bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->
Yfm bs pl rows n bo arr tx log buf msg fence first out((ev,rec)::tail).
Proof.
intros D start Site Price Fetch M N Live Call Before After R Chain Ord Old.
pose proof R as(_ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(Ycz a ev rec Sx)as Low.
destruct(YcuJ input ctxt s0 k a out root stack ev rec tail op hp l _ D Site Price Fetch M N Live Hp Hi Chain Call
(conj(YbDS a ev rec tail Chain)Ord))as(Xu & Obs & Back & _).
pose proof(YaMS a out ev rec tail root stack Chain N(proj1(proj1 Xu))Obs)as Cu.
destruct(YEK a out ev rec hp op Price Fetch M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & K & W).
pose proof(YeS1 a out ev rec op M Fe(proj1 Sx)Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(Yll4 a out bs pl rows n bo arr tx log buf msg fence first _ _ hp hp Old _ _
(J Qj8.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
- constructor;[exact Hp|unfold Yo;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End QB7.

Module Qiv.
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
Import QlV QcH QjB Qf3 Q4W QfR QDP Qas QzN Qp7 QoU QaD QbW QgK QZ6 Qo7 Qi0 QB7 QeX QaR Qaq Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YiP {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
YZ s bs tx msg fence first X /\
exists item address inner,
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg item /\
(forall c k,YV item c k ->YS log YH c k) /\
(forall b len,X b len ->forall c k,YV item c k ->YS b len c k) /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
(forall q,List.In q inner ->Yat(fun b len=>X b len \/YnD ws item b len)q).

Theorem YKY(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,YZ s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,YcJ s p b len ->owns b len /\w2n msg+176<=w2n b) ->
Ycn s bs tx msg fence first frames ->w2n bs<=w2n log ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s frames).
Proof.
intros builder((w0 & i0 & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
(owns & Own & Full)Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
set(X:=fun b len=>(exists p r,List.In(p,r)frames /\YcJ s p b len) \/YnD ws item b len).
assert(Clear:forall q,List.In q inner ->Yat X q).
{ intros q I.
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+ pose proof(YkR s ws bs item Cache Place);lia.
+ right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YHH s hp q d size Rq Seg));lia. }
assert(Base:Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr & Data & Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(Yd8 s bs tx msg fence first _ _ Own _).
intros b len(p & r & I & Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len(p & r & I & Rel)c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+ exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+ right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem Ydbs(t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->X b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros(RT & item & address & next & (Placed & Prefix) & Gaps & Loc & High & (nextP & (rn & Data) & Floor) & Saved)Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(YDR t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len(Back p r I b len Rel)c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(YBL t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first next q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(Ya6 t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_ & p & v & Hit & Rel)|(Above & w & it & Now & Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End Qiv.
