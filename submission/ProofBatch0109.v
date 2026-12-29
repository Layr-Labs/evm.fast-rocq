From Candidate Require Import ProofBatch0047 ProofBatch0044 ProofBatch0098 ProofBatch0102 ProofBatch0105 ProofBatch0094 ProofBatch0108 ProofBatch0103 ProofBatch0099 ProofBatch0080 ProofBatch0089 ProofBatch0067 ProofBatch0054 ProofBatch0000 ProofBatch0018 ProofBatch0066 ProofBatch0035 ProofBatch0004 ProofBatch0055 ProofBatch0001 ProofBatch0027 ProofBatch0063 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0005 ProofBatch0015 ProofBatch0062 ProofBatch0046 ProofBatch0013 ProofBatch0075 ProofBatch0084 ProofBatch0093 ProofBatch0073 ProofBatch0020 ProofBatch0069 ProofBatch0043 ProofBatch0009 ProofBatch0078 ProofBatch0096 ProofBatch0086 ProofBatch0058 ProofBatch0037 ProofBatch0022 ProofBatch0012 ProofBatch0057 ProofBatch0095 ProofBatch0077 ProofBatch0082 ProofBatch0036 ProofBatch0083 ProofBatch0024 ProofBatch0056 ProofBatch0041 ProofBatch0101 ProofBatch0045 ProofBatch0097 ProofBatch0070 ProofBatch0019 ProofBatch0088 ProofBatch0065 ProofBatch0092 ProofBatch0106 ProofBatch0079 ProofBatch0091 ProofBatch0016 ProofBatch0007 ProofBatch0051 ProofBatch0033 ProofBatch0081 ProofBatch0003 ProofBatch0100 ProofBatch0038 ProofBatch0034 ProofBatch0006 ProofBatch0071 ProofBatch0030 ProofBatch0085 ProofBatch0026 ProofBatch0039 ProofBatch0072 ProofBatch0053 ProofBatch0064 ProofBatch0049 ProofBatch0028 ProofBatch0076 ProofBatch0107 ProofBatch0090 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qdy2.
Import Qcs Qdj.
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
Import QIQ Qaht QazL QbDp Q1H Qc2U QST Qc2V QMx QbPf Qc2W Qtj Qa8B Qazm Qa62 QR1 Qax5 Qpa Qvg QbpI QbM Qew Qas QT Qah Qj7 Qan QZ Qbg QaE Qaj QaD QbK QdL QQ Qab Qai QJ QaW Qac Qag Qaa QN QdY QG Qj3 Qad QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Yj2P head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->YaI7 en t rec ->
memaddrs t=memaddrs en ->be t=be en ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped pre ->G pre ->YD origin parent ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YI3 pre bs tx msg ->Ybh8 pre bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Reads.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

refine(Yc09 pre bs pl rows n bo arr tx log builder msg fence first final t End
(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_).
refine(YgAz pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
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
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(Ya1y origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre
(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(K:keeps_key(Yae true)YgW Ybm=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(Ygz1 pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(ReadP:YI3 p bs tx msg).
{ refine(proj1(Yx8 entry p bs tx msg E _)).
destruct(proj1 T)as(hp & old & fresh & warm & L).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact(proj1 L). }
refine(proj1(Yb2p pre entry bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm L H
(N.le_refl _) (eq_trans Di Dom) (eq_trans Bi Byte)_ Reads)).
intros a I.
pose proof(Ysq pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a I)as Bound.
pose proof(proj1(proj2(proj2 L)))as Lim;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YgAs pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Low(conj Seed ReadP)Body Flow TimeP _).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj2(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qdy2.

Module Qcu4.
Import Qan.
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
Import QaA QcH QaNt QvN Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Import Qbpl Qtj QY QZ QbM QlT Qeu QtA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

 
Lemma YhrL {F}(head start x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->Yo x hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n YF<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
Yj t pl 48=Yj x pl 48 ->Yj t pl 56=Yj x pl 56 ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (Pair & (Warm & Fields) & Early).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(YbUk x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros[];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg x t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
destruct Hit as[Hit|(_ & Bound & LowWord & _)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yq by lia;lia.
Qed.
End Qcu4.

Module QbPg.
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
Import QaA QcH QaNt QvN Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Import Qbpl Qtj QY QZ QbM QlT Qeu QtA QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Import Qcu4 QaaU QPb.

Section Catalog.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

 
Definition Yase(x:state 64 F):Prop:=forall y,Yk5 x y ->G y.

Lemma YbKR x:mapped x ->G x ->Yase x.
Proof.
intros M Gx y(Gl & D & B & Low).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M D B _ _ Low Gx).
- intros;now rewrite Gl.
- now rewrite Gl.
Qed.

Lemma YdIJ x y:Yk5 x y ->Yase x ->Yase y.
Proof.
intros(Gl & D & B & Low)Old z(Gz & Dz & Bz & Lz).
apply Old;refine(conj(eq_trans Gz Gl)(conj(eq_trans Dz D)(conj(eq_trans Bz B)_))).
intros q L;exact(eq_trans(Lz q L)(Low q L)).
Qed.

Lemma YaPN x:Yase x ->G x.
Proof. intro H;apply H;repeat split;intros;reflexivity. Qed.

Lemma Yf1k start x y address lo kb:
mapped x ->mapped y ->fresh_step x y ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yase x ->Yase y.
Proof.
intros M My(hp & top & [P T Al Span _ _ D B Old] & Keys & _)PL Before After Low O BA FB Layout Q.
apply(YbKR y My).
refine(YhrL head start x y hp top bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
M P T Al Span D B _ Before After Low O BA FB(fun a _=>Old a)_ _ Layout(YaPN x Q)).
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H & _ & _ & _ & TF & FM & MT & FH & _) & _) & _).
pose proof(Yc7 x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yj;apply Old;rewrite Yq by lia;lia.
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H & _ & _ & _ & TF & FM & MT & FH & _) & _) & _).
pose proof(Yc7 x hp p P H)as ->;pose proof(w2n_lt hp).
unfold Yj;apply Old;rewrite Yq by lia;lia.
Qed.
End Catalog.
End QbPg.

Module Qc2X.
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
Import QbtI Qbe QaB QU QGP Qbd QQ Qat Qab QJ Qac Qag QN Qad Qbo QeK Qaw Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

Import QaaU.
 
Lemma YgmU {F}(s t:state 64 F)ret(P:state 64 F->Prop):
mapped s ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x,P x ->Y7 x) ->(forall x y,mapped x ->mapped y ->fresh_step x y ->P x ->P y) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(Ydf _(YbP 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoT _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]Ybc6,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(YbP 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(YP _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YQj Ybc5,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQj,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YQj gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YQj gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YP _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YfHs after fin(strlit "da")YbpK Yai6 ret Ma(Arena _ Pa)Decision)
as(u & out & Step & R & Q & Eq).
apply(Same out fin Eq);exact(Read Yai6 u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Ma(path_mapped _ _ _ _ Ma R)Step Pa) (proj2(proj2 delegation_readers))Q).
Qed.
End Qc2X.

Module QcJl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkl QdN Qkh Qig Q3j QaiZ QDj QaAU QCE Qom Qas QY QhS QZ Qap QbQ Qxp QaD QaV QQ QjM Qv3 Qao QJ QN QdO QG Qad Qam Qaw Qae.
Import Qtj QbM Qew Qah.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.




Lemma Ye62(head start x t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt r:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw x ev rec ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->G x ->G t.
Proof.
intros G Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Gx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be _ _ Low Gx).
- intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply K;cbn;tauto).
+ refine(Yao(strlit "bal_accounts")YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yao(Yae true)YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End QcJl.

Module QcJm.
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
Import Qnr QaB QjY Qtj Qpa QcsT Qasz Qas QY QT QU QE7 QcK QZ Qap QaE QQ QbS Qbq Qac QbA Qbs QnA QN Qar QcZ Qhz Qad Qcd Qae.
Import Qam Qa4 Qsz Qkl QUK QtZ QJ QaV Qao.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Lemma YlKw {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yv r) ->YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))addr hp(Yas r) ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 Ready Before Low O After Init.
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
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(Ydji head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152)
(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Ready eq_refl eq_refl eq_refl SetCall).
Qed.


Lemma Ye7e(head x z:state 64 HostMemory.HostMemory)ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop:
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
mapped x ->YG ev ->YD x ev ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEg(set_locals ls(dec_clock x))ev ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before Low O After M Fr Act Root Enter.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(s:=set_locals ls(dec_clock x)).
intros Run(addr & Key & start & Start & Rel)Old.
destruct(YMF x s bs pl rows n bo arr tx log builder msg fence first ev eq_refl Root)as(a & b & Tables & (fl & Rows) & A & B).
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first ev fl a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:Yv a=Y8(memory s)ev 168)by congruence.
assert(Field:Yj s msg 152=panSem.Word(Yv a))by(rewrite Addr,A;apply Ybo).
assert(Slot:Yj s ev 168=Word(Yv a))by(rewrite Addr;apply Ybo).
rewrite <-Addr in Rel;pose proof H as H0;unfold Yo in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.

exact(YlKw head s z ev a hp addr v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr M Act Slot Ra H0 Limit Key Run Field Rel Before Low O After
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x s eq_refl Old)).
Qed.
End QcJm.

Module Qc2Y.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaLP QaIq QbOU Qtj Qpa Qas QT QU Qa4g Qape Qan QZ Qaj QaD Qhk QrT QQ QbZ Qa6 QbS Qab Qai Qcf QJ QaW QeR QfY Qac Qaa QaG QN QG Qaz Qam QdZ Qaw Qae.
Import Qaw7 QN1 QNr.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YfV0 input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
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
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(Qaa.Yn _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(YbbC input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1
D M0 Sys VisitEn U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)
PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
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
pose proof(YftI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)
C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
End Qc2Y.

Module Qdy3.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import Qbrt QWp Qap Qxq Qbu.
Import Qcj3 QbPg Qc2Y Qtj Qpa QdZ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiUn head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YG ev ->w2n rec+104<=w2n ev ->Yaw x ev rec ->
Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(before_mark YbU(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->
let L:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y in
record_words x z rec /\(L x ->L z).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After SP Nib OriginHead PL O BA Low Fr Gap St Handles Here At Enter Run Key L.
destruct(YevU address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key)as(Rec & Pass).
split;[exact Rec|intros(Lay & Cat);split;[exact(Pass Lay)|]].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
apply(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YP _ _ _ _ Run M)).
exact(YfV0 input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl
(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))
RM C Idx Order Addr Mode Run).
Qed.
End Qdy3.

Module Qdy4.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QDj QbGM QbJ8 QJ3 QWp QarQ QSD Qaw8 QblJ QeD QKJ Qa9H QR9 QUK Qvg Qas Qxq QY QT QU Qkb Qan QZ Qap Qbu QaE Qgx Qaj QaD Qhk QhE Qkl QQ Qa6 QOR Qab Qai Qao QJ Qac Qaa QN QG Qam Qaw Qae.
Import QbOP Qa5C QhC Qcju QvN Qf3 Qamx QjB QaW Qnl QDP Qi7 Q8u Qcn.
Import QbOU QbYi Qc1T Qpa Qtj Q1H Qaht Q8y QdZ.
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


Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Yj17 head cell dir floor packet stop input ctxt s0 k sys h op ev rec a lower kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YD h ev ->Yl h=Yl s ->
Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->cellP s ev rec a(memory s a) ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
YJ site f args ->reached(before_mark YbU(Yh f0))h site x ->Live ev rec a x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
Packet PL O BA Low SP Nib OriginHead site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX Gx.
destruct Names as[->| ->].
- destruct(YbwX bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter
(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.

pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YbbC input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(YbOl input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)
as(ws & it & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YVW op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YbU _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

pose proof Le as((_ & ((Rz & Cz) & _) & (Ix & _) & _) & _).
refine(Yfo8 input ctxt s0 k sys head cell dir floor packet stop en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg _ Run
(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1(proj1 Cell))))
PL O BA Low SP Nib OriginHead(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)).
intros w q list0 P0 G0 F0 C0;exact(conj(Rz list0 F0)(Cz w q kb C0)).
Qed.
End Loss.
End Qdy4.

Module QcJn.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbTy QyJ Qcj3 QaeS QcuV Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QbOP QeD QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD QhE Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qaz Qy8 Qam Qact Qaw Qa7.
Import QbPg Qc2X QcJl QcJm Qpa Qtj Qdy3 QdZ.
Import Qdy4 Q1H.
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
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YePl head cell dir floor packet stop input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yaz op in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb /\Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target G0 SP Nib OriginHead PL FL O BA FB Gs Packet.
pose proof(YdIJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YbvJ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>YiUn head cell dir floor packet stop address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After SP Nib OriginHead PL O BA FL Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Ev:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ybw1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx & Qx) & T);exact(conj(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ya68 s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YP _ _ _ _ Body Mx)
(Ye62 head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymf in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(before_mark YbU(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
split;[exact(YePe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0))|].
exact(SeedQ z(YP _ _ _ _ Body Mx)
(Yj17 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
Packet PL O BA FL SP Nib OriginHead site f args x p ls rt val z Account Here Visit I0 Enter Body Sender(proj1 Lx0)(HereQ x(proj2 Lx0)))). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(YaHw op h x site args Op Mh Visit Here _).
destruct(wmark(Ygx op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(Ya4C op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ split;[exact(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YP _ _ _ _ Body Mx)
(Ye7e head x z ev args p ls rt val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before FL ltac:(lia)ltac:(lia)Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark YbU(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YgmU en z val(fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E Dom B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(YWA start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Mu My Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YcnF start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|
exact(Yf1k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(conj(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(conj(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QcJn.

Module Qdy5.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbpD QbwN QXH Q1H QbPg Q8v QcJn QWp QSD Qtj QnJ QeD QKJ Qcj8 QaEf Qvg Qa4m Qas Qxq QT Qfq Qb8 Qan Qap Qbu QaE Qgx QbQ QaD QaV Qbr Qkl QaM QQ Qa6 Qai QJ QaW Qac Qag Qaa QN QG Qaz Qj3 QdZ Qaw.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj3b head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->Ys1 bs pl rows n bo arr tx log builder msg fence first mid) ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre /\Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YePl s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Yrj pre t ev ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t).
{ intros pre L Tail;exact(YdRi s pre t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Gap L Tail). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L & Q).
exact(Reject t LiveP(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L & Q).
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(Yrj pre t ev))as[Tail|No].
{ exact(Reject pre LiveP Tail). }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaN _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
exact(Y1Q bs pl rows n bo arr tx log builder msg fence first mid t Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qdy5.

Module Qdy6.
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
Import QaVl Q5W QVc QaRX QayA QakG QbjP QY QT Qa2 QU Qb8 QcK QcW QZ QbF Qap Qko Qbg Qcc QaE Qaj QsY QbK QQ QbS QiP QAX QgB QyW QoL Qab Qai QJ QaW Qac Qag QbA QiX Qj4 Qaa QN QG QxG QsB Qj3 Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma YjRu input ctxt s0 k s t msg kind ret hp fp sp hA hK:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbK hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Y8(memory s)msg 120)+63<dimword 64 ->
Yj s msg 152=panSem.Word hA ->Yj s msg 160=panSem.Word hK ->
w2n hA+32<=scratchStart ->w2n hK+32<=scratchStart ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yj t child 168=panSem.Word hA /\Yj t child 176=panSem.Word hK.
Proof.
intros D start R Kd Ms P O Low Fit F120 GA GK BA BK Run.
assert(LA:Y8(memory s)msg 152=hA)by(unfold Y8;unfold Yj in GA;rewrite GA;reflexivity).
assert(LK:Y8(memory s)msg 160=hK)by(unfold Y8;unfold Yj in GK;rewrite GK;reflexivity).
destruct(YbKK input ctxt s0 k s t msg kind ret hp fp sp D R Kd Ms P O Low Fit F120
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Run)as(child & -> & Ev & (CA & CK) & _ & _).
exists child;split;[reflexivity|split;[exact Ev|split]].
- rewrite Ybo,CA,LA;reflexivity.
- rewrite Ybo,CK,LK;reflexivity.
Qed.

Lemma Yj3m input ctxt s0 k lower(s t:S)ev rec tail root stack aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm s ->
lower<=clock(snd(evaluate(Ybm,s))) ->
Yj s ev 168=panSem.Word aa ->Yj s ev 176=panSem.Word ak ->
w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->YbKd false s t ev rec ->
Yzd s ->
exists child cr,YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
Yj t child 168=panSem.Word aa /\Yj t child 176=panSem.Word ak.
Proof.
intros D start U Pairs Root Time HA HK BA BK.
intros Chain Nest Ms Ga Fr0 Gap0((Ev & Old & Emp0 & _) & _)Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len)Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YxK entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YjRu input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg aa ak
D(Yn _ _ _ _ _ _ Root LocalOpen)K M P Ord(N.le_refl _)Room CodeRoom
ltac:(unfold Yj;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Addr HA))
ltac:(unfold Yj;rewrite(f_equal fst Data:memory en=memory site);exact(eq_trans Stor HK))
BA BK Open)as(c & [= <-] & _ & AA & AK).
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Reach.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Reach(or_introl eq_refl))as Empty.
assert(Mapped:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ LocalStart))as Tf.
rewrite Body in Tf.
destruct(Ybh9 input ctxt s0 k lower entry final child cr out msg D Mapped Reach Empty Ev' Cur' Fr Gap Bottom Ptr Q U Pairs Tf Body)
as(Ef & Cf & _ & KeepF).
exists child,cr;unfold YD in *;rewrite(f_equal snd Final:globals t=globals final).
refine(conj Ef(conj Cf(conj Fr(conj Bottom(conj Gap _))))).
assert(L:forall i,i=168 \/i=176 ->Yj t child i=Yj opened child i).
{ intros i I;destruct(Yexd child cr i Fr Gap I)as(Away & Hi).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite KeepF by first[lia|now right|left;right;exists i;auto|exact Away].
apply Above;lia. }
rewrite !L by auto;auto.
Qed.
End Qdy6.

Module QcJo.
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
Import QbPf QnJ QbTv QA6 Qcj QY Qap QaE QdN QlT Qcf QbA Qbf QaG QN Qar.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma Ygjh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n(Y8(memory s)ev 168)+32<=scratchStart /\w2n(Y8(memory s)ev 176)+32<=scratchStart.
Proof.
intros((hp & old & fresh & warm & H & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _) & (bound & R) & L).
destruct(YSu s hp bound ev msg old fresh warm a b _ W Group R L)as(_ & Ta & Tb).
destruct R as(A & B & _);rewrite <-A,<-B.
change(w2n hp<=scratchStart)in Lim.
assert(Bound:forall r,Ybb s hp r ->w2n(Yv r)+32<=scratchStart).
{ intros r(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str(Yv r)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
lia. }
exact(conj(Bound a(proj1 Ta))(Bound b(proj1 Tb))).
Qed.

Lemma YgAD(pre t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev child cr:
Ybh8 pre bs pl rows n bo arr tx log builder msg fence first t ->
Ybx pre msg ->Ybf pre ev msg ->
YD t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj t child 168=panSem.Word(Y8(memory pre)ev 168) ->
Yj t child 176=panSem.Word(Y8(memory pre)ev 176) ->
(exists e r,Ya0 t e r) ->Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros(((T & _) & _ & Slots & _) & Reads)Order(A & B)Ev Cur Fr Lo Gap AA AK(e & r & St).
pose proof St as(E & C & _);unfold YD in *;rewrite Ev in E;injection E as <-.
rewrite Cur in C;injection C as <-.
assert(M:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory pre)msg i).
{ intros i I;unfold Y8;f_equal;apply Slots;destruct I as[->| ->];cbn;auto. }
refine(YcxP t child cr bs pl rows n bo arr tx log builder msg fence first T _ Reads Fr Lo Gap St _).
- unfold Ybx;rewrite !M by auto;exact Order.
- unfold Ybf;rewrite !M by auto;rewrite <-A,<-B.
unfold Y8 at 1 3;unfold Yj in AA,AK;rewrite AA,AK;auto.
Qed.
End QcJo.

Module Qdy7.
Import Qlj.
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
Import QaG0 QaVl Qaht QauF Qcu3 QXH QaSC QaDT Q1H Q5W QbwM QaSB Qdy2 Qdy5 Qbrz QST QWp QarQ Qdy6 QcJo QSD QbpC Qtj Qa8B Qafz QnJ Qaw8 QayA Q4v QR1 QakG QblJ QbTD QaIP Qvg QaMZ Quw Qas QY QT Qb8 Qan QcK QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr Qkl QQ QaQ Qbp Qab Qkv Qai Qcf QJ QaW Qac Qag QbA Qaa QN QG Qaz QdZ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yj2W cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists e c,Ya0 t e c) ->Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (Target0 & Marks & _)
Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEa s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yj3b s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target SP Nib(YjS input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target & PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact E).
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaQK s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YaJX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaI4 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YaJY s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

pose proof(Yb5G s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(YvP input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables & Journal).
pose proof(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ybw2 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYh h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YF)with 2701132496 in Floor;lia).
assert(Initial:YmK s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ybh7 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(Yj2P pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys
input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt
(YP _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(YjS input ctxt s0 k sys driver head D Root Path)Inp FP FB
(YPm pre bs pl rows n bo arr tx log builder msg fence first JointPre))as Heap.
destruct(Ygjh pre bs pl rows n bo arr tx log builder msg fence first ev a b New)as(BA0 & BK0).
assert(LenLog:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log. }
assert(Cen:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(f_equal fst Same) (proj2(proj2 PreChain))))). }
assert(K:forall i,Yj en ev i=panSem.Word(Y8(memory pre)ev i)).
{ intros i;unfold Yj;rewrite(f_equal fst Same:memory en=memory pre);exact(Ybo pre ev i). }
destruct(Yj3m input ctxt s0 k lower en mid ev rec tail root stack _ _ D U P Here Clock
(K 168)(K 176)BA0 BK0 Cen N Men Aen Fr Sep St LenLog
(Yb7K false en mid ev rec(proj1 Men)Aen Fr Sep St LenLog Logic.I Gen)Rows)
as(ch & cr & ActC & CurC & Fc & LowC & GapC & AA & AK).
refine(YgAD pre mid bs pl rows n bo arr tx log builder msg fence first ev ch cr Heap(proj1(proj1(proj2 Gpre))) (proj2(proj2 New))ActC CurC Fc LowC GapC AA AK _).
destruct Post as(e & c & S0).
exists e,c;exact(YpM t mid e c(eq_sym(eq_trans(End value Ret)Out))S0).
Qed.
End Qdy7.

Module QbKu.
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
Import QJf Q3j QjB QhC Qa8s QcuB Qaht Qh0 Qf3 QvN QCE Q8u Qvg Q8y QDP Qas QT Qan Qp7 QaK Qbg QaD Qa6 Qai QJ Qac QN QdY QG Qaz Qad Qbl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ycog input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)en ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->Yl t=Yl z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb /\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Yb7 a ws bs ->
Ygj bs pl bo tx log msg fence L item ->
Ybs a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
YbB a ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first /\Yb7 t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(YkR a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(YbN _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Yhiw input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- destruct Result as(Rz & Cz & Band).
refine(conj(YcK z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz)
(conj(YcD z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(YgX a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia)Top);apply Outside;lia. }
split.
- destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt & Ct & Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Stored as(w & q & _ & _ & _ & Pa & _ & C & _).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa(proj1 Gap)Ra Ca)as(Rt & Ct & _);exact(conj Rt Ct).
Qed.
End QbKu.

Module QbpT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaVk QZi QUL QaeS QWp QarQ QKJ QbpS Qvg Q8y Qas QT QU Qke Qb8 Qap QaD Qa0 QQ Qab QJ Qac Qag QbA Q9n QaR QN Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Ydp2(start x t:S)ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya x(strlit "contract_address")ca ->
Ywu x(Y8(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(Ys4,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga)Write Layout.
destruct(YjR x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_ & _ & _ & _ & Cell).
unfold Ys4 in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")Ynr p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[Ynr extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(YiR start z(set_locals(locals x)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl
(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a Ynr p l sh _
M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I(ex_intro _ ca(conj Arg Safe))Layout)).
Qed.
Definition YhcY(start:S)kb(post last:S)ev rec ca o:Prop:=
exists u w final,
reached after_sender post Ygs u /\Yl u=Yl post /\
evaluate(Ys4,u)=(None,w) /\reached after_sender post Y9J w /\
Ya w(strlit "contract_address")ca /\Live ev rec(ev+n2w 112)%w w /\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,YZ w bs tx msg fence first owns /\owns ca 24) /\
evaluate(Y9J,w)=(o,final) /\Yl last=Yl final.

Theorem Ykry(start:S)kb(post last:S)ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya post(strlit "contract_address")ca ->Ywu post(Y8(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,YZ post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YaqI post last o ->YhcY start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yhv _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Ywu u(Y8(memory u)ev 168)ca).
{ change(Ywu(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exact(Ydp2 start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
(YiR start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End QbpT.

Module Qbum.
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
Import QDj QaKI QZi QbpT Qf3 QaeS QvN QWp QarQ Qcav Qcjz Qamx Qvg QDP Qas QT QU Qfq Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yhbm(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YRv v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YRv,v)=(o,final) /\Yl last=Yl final.

Theorem Ykq3 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhcY s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
Yhbm start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & _ & High & (owns & R & Own) & Run & Exit).
destruct(Ycz5 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ycy8 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR w ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yqz en z ws bs).
{ exact(Yc5V ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(Ycz s ev rec St)Q))).
- exists more;exact(conj(YgR z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qbum.

Module QbeP.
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
Import Qa5x QPY QZi Qbum QRK QaXW QWp QaEJ QPW Qvg Qas QY QU Qap QWz QaD QQ QgR Qab QJ Qac Qaa QaR QN.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yaf0 x z ev:YG ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr(G & D & B & W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia].
Qed.

Definition YhbE(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFg v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YFg,v)=(o,final) /\Yl last=Yl final.

Theorem Ykrg start kb post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yhbm s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yvh ev rec v last /\refund_path v last) \/
YhbE start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yvh ev rec v final).
{ refine(YaQW ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto. }
split;[|exact(refund_trans v final last(Yaf0 v final ev Fr(conj G(conj D(conj B W))))(YAR final last Exit))].
exact(YvY ev rec v final last Back(YIL ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YPc post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(YWA start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 v u ev Fr Move)Lv)as StoredU.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QbeP.

Module QbG8.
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
Import QDj QaV9 Qf3 QvN QWp QarQ Qa9H Qa5C Qvg QDP Qas QT QU Qan Qap Qaj QaD QQ Qa6 QOR Qab Qai QJ QaW Qac Qag Qe4 Qaa QaR QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem Yiqh input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x /\Ya x(strlit "addr")target /\
Held x /\C x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns & R & Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Y8T input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YgR mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR en ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST e bs tx msg fence first target
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk & Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaN _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Yak1 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End QbG8.

Module Qbxa.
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
Import QDj Qa5x QPY QZi QbeP QbG8 QbX2 QaeS QWp QarQ Qvg Q8y Qas QY QT QU Qke Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yhbx(start:S)kb(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\Ya x(strlit "addr")ca /\
Live ev rec(ev+n2w 112)%w x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit /\reached after_sender post gc_t2 z /\
Ya z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem Ykq9 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhbE s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
Yhbx start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Yiqh input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Q8y.YiR start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YPc w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qbxa.

Module Qbun.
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
Import QDj Qa5x QPY QZi QaV9 Qbxa QbX3 QbYp Qf3 QaeS QvN QWp QarQ QbX4 Qamx Qvg Qbdv QDP Qas QY QT QU Qke Qb8 Qan Qap QaD QQ QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YhbA(start:S)kb(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\Ya z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec(ev+n2w 112)%w z /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,YZ z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem Ykrc input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
Yhbx s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
YhbA start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\Yqz x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I & H & Band & Keep).
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(Yck0 ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(Yc65 ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YPc x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qbun.

Module QbTE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qca2 Qbrv QLy Qcbo QbKc Qbru Qf3 QvN Qaf6 QWp QSD Qaxv Qbgm QeD QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QDP Qas QY QT Qah Qkb Qau Qel Qb8 Qan QaK Qap QbQ Qaj QaD QhE QawO QbY QUu Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa Qjr QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YbXa input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Out:YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
}
pose proof(Yijg s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx & T);exact(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YaTR s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\YJ q f args).
{ destruct early;[exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YbNc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
destruct Lx0 as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End QbTE.

Module QbYE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QLy QbTE QaeS QWp QSD Q4v QKJ QaIP Q8N QaAU QUK Qvg QaIQ QaMZ Qas QY QT Qel Qb8 QeJ Qan QaK Qap Qcc QbQ QaD QhE Qbr Qkl Qa6 QbS Qai QJ Qac QN QG Qad Qaw Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yckb input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(creation_prefix second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YaK s ev rec tail ->
Yo s hp ->w2n hp<=scratchStart ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Yek bs tx msg fence first s ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\YzL s pre ev rec /\
Yek bs tx msg fence first pre /\
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St
Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev(proj1 Chain))as Target.
destruct Init as(a0 & b0 & Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):Yjt s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Yel ev rec' watch ->
Yen ev rec' watch ->cellP s ev rec' watch(memory s watch) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
QKJ.record_words s pre rec' /\storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YjR s ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep & LayoutPre).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN s pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(Y6n s pre ev rec tail root stack bs tx msg fence first
Chain Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End QbYE.

Module Qbxb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkv BBCopy Qqx QbC7 QiF QhR QT Qke QeJ QaK Qbj Qcc QbQ Qc6 QQ QaQ QbS Qbp Qai QcL QJ Qac QeX Qaa QN QG Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
End Qbxb.

Module Qbxc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j QvN QaGY Qvg Q8y Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qni QiU QN Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeEt(start s u:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(YiR start t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YiR start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)
as(ws & item & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(YhF t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev & Cur & Empty & _).
destruct(YsT entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(YiR start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+ apply(YgX entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+ refine(Yxj ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(YaZC bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End Qbxc.

Module QbDv.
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
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD Qaxv QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YelQ(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Ycx bs tx msg fence first s ev ->
Yn5 s ev rec ->
(exists tail root stack,YaK s ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid y r ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YzL s pre ev rec ->Yek bs tx msg fence first pre ->Q pre ->
evaluate(Yby,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybjj en mid ev bs tx msg fence first o ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YfLd op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
YelQ start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields)Old
Layout Good SP Next.
pose proof Old as(Target0 & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEt start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Yckb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(YO0 h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YiR start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YhF pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YM9 _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QbDv.

Module QbrM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrA Qbun Qa5x QPY QZi QbeP QFO QWp QeD QaEJ Qvg Qas QY QT QU Qap QaD QQ Qab QJ Qac Qaa QaR QN.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yhcg(start:S)kb(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\Ycv bs tx msg fence first en addr /\
Live ev rec(ev+n2w 112)%w en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrq start kb(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YhbA s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
Yhcg start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YawX u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(YPc p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re & Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YWA start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 p en ev Fr G)Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Yk7 bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QbrM.

Module QbKv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QbJ9 QaPZ QhC Qf3 QaeS QvN QJ3 QWp QarQ QbjQ QeD Qa5C Qamx Qvg QDP Qas QT QU Qke Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QgR Qai QJ QaW Qac Qaa QmP QN QG Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Ycj9 input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR pre ws bs item(proj1 Cx)Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique pre ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(YgX pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:Yqz g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia)High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaVI input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+ assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct(YkJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(Yak1 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End QbKv.

Module Qcbq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjB QhC Qau2 Qaht Qh0 Qf3 QvN QWp QeD Q8u Qvg QYe Quw QDP Qas QT QBZ QU Qp7 QaK Qap QGB QaD QQ Qa6 QJ Qaa QN QG Qaz.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Ydbd input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)u ->
mapped start ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:Yol tx addr \/Yb4 u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(YbRP u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_ & _ & _ & _ & _ & _ & Band).
assert(Step:forall w q labels,Yb7 s w bs ->
Q8u.Ygj bs pl bo tx log msg fence labels q ->
Qp7.Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->
YbB s w q kb bs pl rows n bo arr tx log builder msg fence first ->
Qp7.Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels /\
YbB t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(YkR s w bs q(proj1 Cs)Pl)as(Low & Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb
M0(Yn _ _ _ _ _ _ Site Path)Low Top Gap0 Order High After
(conj RM(conj Index(conj Floor All)))K(Rows labels Rs)(Cache w q kb Cs)Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl(proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt & Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(YgX u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(YkR s ws bs item(proj1 Cx)Placed)as(Low & Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End Qcbq.

Module Qcbr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QDj QhC QE0 QPl QbJ7 Qf3 QaeS QazK QvN QJ3 QWp QarQ QeD Qb9 Qa9H Qa5C QbrB Qamx Qvg QDP Qas QT QU Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QOR Qai QJ QaW Qac Qag Qaa QaR QN QkW QG Qad Qa7.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YlmR input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Ycv bs tx msg fence first u addr /\Live ev rec a u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns & R & Own)Run.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\YeG g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Key.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(YkJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(YaDJ input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(YfL g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yb4t x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(YgR x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgF z u _ _ _ _ _ addr Keep).
apply(Yk7 bs tx msg fence first g z addr Preserve).
exact(YgF x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yqz g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaVI input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+ pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(YkJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(Yak1 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qcbr.

Module QbKw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGw QIQ QZi QbrM Qaht QazL QE0 QFO Qcbq Qcbr QPb QWp QbKf QeD Qb9 Qvg Q8y Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG Qaz.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YlmP(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrv input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yhcg s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
exists hit,YlmP start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YlmR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(Ydbd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT & Step).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split;[exact(YiR start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPb.Yk5(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End QbKw.

Module QbDw.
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
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yeln(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YaqG y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Yb4 after bs tx msg fence first ca ->
Yn5 after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
Q after ->YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YfLf op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yeln start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YelQ start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YelQ.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail & root & stack & Chain & Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Ycj9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(YcUI _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(YWA start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YaT9 h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
pose proof(Ykq3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(Ykry s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm))as Alive.
destruct(Ykrg s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(YWA start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(Ykq9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(Ykrc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(Ykrq s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(Ykrv s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ya24 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YcLK after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy & Back).
split;[exact(YWA start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ya3p _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+ intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YQE _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(YaUv _ _ _(proj1 Me)_ _ Caller).
* unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 s after ev rec _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))_).
intros q0([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End QbDw.

Module QbYF.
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
Import QhC QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW Qaht QE0 Q5W QeD Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg Qcc QFC QaD QQ Qa6 QbS Qab Qai QBe QJ QaW Qag Qaa QmP QN QkW QdY QG Qaz Qbl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yelc(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached Yz s YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\Yaw a ev rec /\Yaw z ev rec /\
Yn5 a ev rec /\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem YfKn op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yelc start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yeln start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold Yeln.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(YbW6 a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(YafB a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YaNj en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(Ycog input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz & Dz).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(YaAu en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(YiR start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yei z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(YiR start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QbYF.

Module QV3.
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
Import QIQ QbTo Qb3M QSu QbYF QaDC QSv Qa09 Qaht QazL QE0 Qf3 Q1H QvN QyV QaRb QeD Qb9 Qamx Qvg QbpI QDP Qas QY QT Qah Qan QaK QZ QbF Qbg QaD QQ QiP Qai QcO QJ QaW Qac Qaa QN QG Qad Qbl Qaw.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y5e:forallb(fun k=>forallb(Qah.entry_ok k YagP)(functions guestAst) &&
Qah.keeps_key k YagP(Yh guestFn_frame_open))YqZ=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem YfJ4 input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n YF<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yce s ->Yelc boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent & pr & _ & _ & _ & E0 & _).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
unfold Yelc.
intros a z last ev rec ca sender sp m v(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqZ ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YmK s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ya1y s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YekT z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:YmK s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbN _ _ _ _ At);exact(YbN _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb Layout Good E0)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct Stored as(ws & item & L & Work & PW & Placed & Loc & Prefix & _).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(YgX z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(YkR z ws bs item(proj1 Prefix)Placed)as(Bot & Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[YqZ List.In];auto 8).
destruct Prefix as((_ & _ & _ & _ & _ & N0 & _) & _);exact N0. }
assert(Band0:Yqz z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old1 & fresh1 & warm1 & _ & _ & Lim1 & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End QV3.

Module Qdy8.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qac Qaf Qci Qag QLM Qb9l QBh QjN Qbu QY.
Import QQk QR6 Q6C QbjG.

 
Theorem YiDY {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)Yd2=Some(ValWord key) /\Yo t hp /\
w2n hp=w2n key+128.
Proof.
intros M A Run;destruct Yeru as(Checked & Good).
destruct(YeLU _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(Yjy _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(YfW _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(YdFL Yye YHz _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YaB(Yk2 Yd2 32)_ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(Yr6 u b Yd2 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=Yaa key(n2w 32))in *.
destruct(YaB(Yk2(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y & Header & End).
assert(P:Yo b next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Yr6 b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists key,(Yaa next(n2w 96));refine(conj Base(conj Al(conj _(conj _ _))));[| |].
- change(FLOOKUP(globals(Yl t))Yd2=Some(ValWord key));rewrite Exit;change(FLOOKUP(globals y)Yd2=Some(ValWord key));rewrite G',G,!FLOOKUP_UPDATE;reflexivity.
- change(Yo(Yl t)(Yaa next(n2w 96)));rewrite Exit;change(Yo y(Yaa next(n2w 96)));unfold Yo;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
change(w2n key<=2952790016)in Limit.
pose proof(YbTD key 4 Al ltac:(change(dimword 64)with 18446744073709551616;lia))as First.
change(w2n next=w2n key+32)in First.
assert(Next:w2n next mod 8=0)by(rewrite First,N.add_mod by lia;rewrite Al;reflexivity).
pose proof(YbTD next 12 Next ltac:(change(dimword 64)with 18446744073709551616;lia))as Second.
change(w2n(Yaa next(n2w 96))=w2n next+96)in Second;lia.
Qed.
Lemma YiD7 {F}(s t:state 64 F):
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
exists key hp,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals t)Yd2=Some(ValWord key) /\Yo t hp /\w2n hp=w2n key+128.
Proof.
intros M A Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YiDY(set_locals ls(dec_clock s))z v M A Ev)as(key & hp & B & Al & K & P & Range);exists key,hp;refine(conj B(conj Al(conj K(conj P _))));lia.
Qed.
End Qdy8.

Module Qc2Z.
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
Import list.
Import extra.
Import Parameters.
Import QbP Qlb Qs0 QT Qah Qau QR6 Qax QaU Qaj Qct Qba QacC Qbk Qbi Qa0 QbY QcS QQ Qab Qaf Qao QJ Qfj QaS QbG QbB Qaa Q6C QiO QN QG Qjv Qez Qc0 Qad Qam Qav Qaw Qben.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qb2U QbjG Qdy8.
Definition YfZP {F}(x u:state 64 F)p:=
reached YC8 x p u /\
exists key hdr hp,FLOOKUP(globals x)Yd2=Some(ValWord key) /\
FLOOKUP(globals x)header_key=Some(ValWord hdr) /\Yo x hp /\
w2n hdr+96<=w2n hp /\w2n hp=w2n key+128.

Lemma YlgD {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YO1 YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->YO1 p=true ->reached(YOi xs)e p u ->
let x:=YQC e(List.app xs[YO7])in reached(YOi xs)e YC8 x /\YfZP x u p.
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YaWe YO7 YC8 e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(YiD7 e t M A Run)as(kb & hp & _ & _ & B & Ptr & Eq).
destruct(Ydua e t M A Run)as(hdr & top & W & H & Bound).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
unfold YQC;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
split;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|].
split;[exact R|exists kb,hdr,hp;split;[exact B|split;[exact W|split;[exact Ptr|lia]]]].
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YaWe a(YOi rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R)
as(Seen & End).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;split;[|exact End].
eapply Yn;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run)]|exact Seen].
Qed.

Theorem YfMS {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YO1 p=true ->reached QG.entry_call start p u ->
reached QG.entry_call start YC8(Y3C start) /\YfZP(Y3C start)u p.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(YaWe Yf2 _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(YlgD Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest)as(Seen & End).
unfold Y3C,YQC;fold en;cbn[List.fold_left];rewrite Mem;split;[|exact End].
eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact(seq_right_run _ _ _ _ Mem)]|exact Seen].
Qed.
End Qc2Z.

Module Qc20.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb2U QoM Qlb QT Qah QaSv Qax Qan Qcu QbO QiB QbGu QQ QfC Qf1 QpR QaY Qaf Qao QJ QaS Qjr QN Qjv Qpj Qfa Qad.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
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
Import list.
Import extra.
Import Parameters.
Import QbP Qlb Qs0 QT Qah Qau QR6 Qax QaU Qaj Qct Qba QacC Qbk Qbi Qa0 QbY QcS QQ Qab Qaf Qao QJ Qfj QaS QbG QbB Qaa Q6C QiO QN QG Qjv Qez Qc0 Qad Qam Qav Qaw Qben.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition YbeV(p:prog 64):=match p with
|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "fork_init")
|_=>false end.
Example fork_prefix_marks:
forallb(YaE YbeV YZF)(functions guestAst)=true /\
forallb(YaE YbeV writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yeui {F} p q(e u:state 64 F)target:
YbeV(Seq p q)=false ->code e=Yi ->excludes_site YbeV YZF p=true ->YbeV target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Skip C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 fork_prefix_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Local Definition before_ripe:=fst(split_sequence 6 YC9).
Local Definition from_ripe:=snd(split_sequence 6 YC9).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(YaE YbeV YN5)(functions guestAst)=true /\
init_spine YbeV YN5 6 YC9=true /\
init_spine YbeV YN5 2 from_ripe=true /\
forallb(YaE ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YUK=true /\
excludes_site YlV Yl9 after_blake=true /\
YjK[]after_blake=true /\YhO after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 YoD)) &&
(snd gc<=?w2n YF))YUK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem Yjoq {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)YUK ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
YbeV p=true ->reached YoD s p u ->
exists hp,Yo u hp /\YFO u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(Yeui Yf2 _ s u p eq_refl(proj1 M)eq_refl Mark Path)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(Yeui Ymg _ a u p eq_refl(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(Yeui YmB _ b u p eq_refl(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YP _ _ _ _ Sponge Mb))as Cc.
destruct(YahO _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YaEp 6 YC9 c d Before)as ToD.
pose proof(YN _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:YaG(w2n YF)(globals d)).
{ refine(Ym0 YC9 c(w2n YF)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)YUK ->In(key,span)statT).
{ unfold YUK,statT;cbn[In];tauto. }
assert(Initial:YFO d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 YoD),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yao _ _(YFC _ _(Members _ _ I)) (fst(split_sequence 9 YoD),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(YahO _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq Yc6O(Seq YcI2 panLang.Skip),d)=(None,e))in Both.
destruct(Ya3 _ _ _ _ Both)as(mid & R & Rest).
destruct(Ya3 _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(YdCP d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(YN from_ripe d CodeD _ _(YaEp 2 from_ripe d last Both))as Ce.
assert(End:YaG(w2n he)(globals u)).
{ refine(Ym0 after_blake last(w2n he)Ce _ YbeV
(proj2 fork_prefix_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaT _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yam _ _(YFC _ _(Members _ _ I))after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.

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
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qig Qca0 QkY QT Qah Qny QaSv Qau Qaj QbjG Qba Qbi QiM Qnp Qa0 QbY QbGu QcS QQ Qab Qaf Qvn QJ Qfj QbG QbB QN QG Qpj Qc0 Qad Qam Qav Qben.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YjcZ input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YC8 u ->
exists hp,Yo u hp /\YFO u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yad _ _ _ D).

destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YUK ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YUK in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybqb key(n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(Yjoq entry u YC8 M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.
End Qc20.

Module Qcu5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qig Qca0 Qcuz QT Qah Qny QaSv Qau Qaj QbjG Qba Qbi QiM Qnp Qa0 QbY QbGu QcS QQ Qab Qaf Qvn QJ Qfj QbG QbB QN QG Qpj Qc0 Qad Qam Qav Qben.
Import Qdq QcJf QcJg Qa8B QcJh Qa31 QbCj QkY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example input_globals:
root_keeps Ygc=true /\root_keeps Yns=true /\
keeps_key Yg3(sallow Yg3)Ygc=true /\keeps_key Yg3(sallow Yg3)Yns=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qc2Z Qc20 QCm Qih QacC Q6C QR6.
Local Example stat_after_key:root_keeps YC8=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yeuj input ctxt s0 k st pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
YKG start pl ->Yho start pl ->
exists digits hdr,FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n pl /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n pl /\YFO st(w2n pl).
Proof.
intros D start Site Key Dig.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad guestAst _ s0 D)as Base.
destruct(Ya5 _ _ _ _ Site)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(YaIp HostMemory _ start _ st _ M Path Tail eq_refl)as(d & c & At & Run & Suffix).
destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)as(dg & Hdg & GD & _).
destruct(YfMS start d Ygc M Base eq_refl At)as(Reach & Visit & kb & hdr & hp & K & GH & Ptr & Limit & Size).
destruct(YjcZ input ctxt s0 k _ D Reach)as(base3 & H3 & Rooms).
unfold Yo in Ptr,H3;rewrite Ptr in H3;injection H3 as <-.
pose proof(Key kb K)as Bound.
pose proof(Dig dg Hdg)as DigitBound.
pose proof(YN _ _(proj1 M)_ _ Reach)as C0.
destruct input_globals as(G1 & G2 & D1 & D2).
pose proof(YN _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals st)key=FLOOKUP(globals(Y3C start))key).
{ intros key span Member.
unfold root_keeps in G1,G2;rewrite forallb_forall in G1,G2.
rewrite(proj2(Yam _ _(YFC _ _ Member)_ _ _ _ Cc(G2 _ Member)Suffix)).
rewrite(Yao _ _(YFC _ _ Member)(Ygc,d)CodeD(G1 _ Member)_ _ Run).
pose proof stat_after_key as G3;unfold root_keeps in G3;rewrite forallb_forall in G3.
exact(proj2(Yam _ _(YFC _ _ Member)_ _ _ _ C0(G3 _ Member)Visit)). }
exists dg,hdr;refine(conj _(conj DigitBound(conj _(conj _ _)))).
- rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cc D2 Suffix)).
rewrite(Yao _ _ YaLV(Ygc,d)CodeD D1 _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- lia.
- intros key span value I G.
rewrite(Keep key span ltac:(unfold statT;cbn[List.In]in I|-*;tauto))in G.
pose proof(Rooms key span value I G);lia.
Qed.
End Qcu5.

Module Qcj9.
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
Import Qfm Qig Qcjs Qa6U QbOg QbGq QT QbJN Qah Qny Qcr QaSv Qan Qap Qbw QaU QaE QbjG QaL Qbws QHp Qa6T Qbk Qnp QaV QbOf QbOe QbOk QbOh QbOj Qbt2 QbCY Qbdo Qhn QY0 Q7H QhN QGS QdW Qh7 QbOd Qaf Qao Qs2 QJ QbOi QGH QHJ Qaa QN QaJO QG Qpj Qad QbU QpA.
Import Qa8B Qcj7.
Open Scope N_scope.
Local Opaque evaluate.
 
Import Qcu5 QCm Qih.
Theorem Yeug input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->
reached prologue s YgL head ->
YD head child -> YG child ->
w2n YF<=w2n bs ->YKG start bs ->Yho start bs ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(YgL,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Key Digits Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qa6T.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Qfm.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(Yc9 Yd6 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yeuj input ctxt s0 k st bs D InitAt Key Digits)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YFO head(w2n a)).
{ refine(YbtH _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YN _ _ C _ _ Root)as Code.
refine(Ybd5 head t r(Yij a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yc16 head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qcr.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qcr.bodyof name=Qhn.bodyof name)by(unfold Qcr.bodyof,Qhn.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(Ycxp handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:YFO handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YKP p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(Ybgf input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qhn.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybwa head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YgL)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(Ybi7 input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(YbtI head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:YCV head h x pad)by exact RG.
assert(B:Qhn.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybv9 head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeI(Qhn.bodyof b2R)handler a).
{ refine(Ybn5 head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Ybnh name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YF<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.Qbws.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YbtD YaWA kzg_in head actual als art child a(proj1 kzg_check)YbtC M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yboc head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Ybvx head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(Ya5h input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(Ybxh head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YbvL head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(Ya5d input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yam _ _(YFC _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YbuK head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold Ykl;lia. }
assert(Full:YeI(Qhn.bodyof name)handler a).
{ refine(Ybph head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qcj9.

Module Qcu6.
Import Qan.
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
Import QaA QcH QaNt QvN Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Import Qbpl Qtj QY QZ QbM QlT Qeu QtA QQ.
Import QaG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

 
Lemma Yg0c {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->Yo x hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,(w2n bs<=w2n a \/w2n YF<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
Yj t pl 48=Yj x pl 48 ->Yj t pl 56=Yj x pl 56 ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem P48 P56
(p & old & fresh & warm & Lay) (Pair & (Warm & Fields) & Early).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[left;exact(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(YbUk x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros[];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg x t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
destruct Hit as[Hit|(_ & Bound & LowWord & _)];[|apply Mem;lia].
destruct Hit as[<-|[<-|[<-|[<-|[]]]]];[exact P48|exact P56| |];apply Mem;rewrite Yq by lia;lia.
Qed.
End Qcu6.

Module QcJp.
Import Qcs Qdj QaMV.
Import Qan.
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
Import QaA QcH QaNt QvN Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Import Qbpl Qtj QY QZ QbM QlT Qeu QtA QQ.
Import QaG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Lemma Ye3V {F}(head x t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->Yo x hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory x a) ->
(forall a,YaGP head bs pl bo a ->memory t a=memory x a) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->G x ->G t.
Proof.
intros G Mx P Pt Al Span Dom Byte Keys Before After Low O BA FB Mem Protect
(p & old & fresh & warm & Lay) (Pair & (Warm & Fields) & Early).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A;apply Mem;[exact(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split.
- refine(YbUk x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span _ _ _ _ Dom Byte Low ltac:(lia)After _ LK).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros[];apply Keys;cbn;tauto.
+ intros;apply Mem;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg x t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit).
exact(Protect a Hit).
Qed.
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
Import Qkh QDj Qf3 Qaf6 QWp Qb9 QbjN Qvg Qbdu QDP Qas Qan QaD Qlj Qai Qcf QJ QaW Qaa QkW QG.
Import Qcu6 Qtj QdZ Qaj.
Import QaVl Q5W QbjP QY QT Qah Qa2 Qb8 QLk QcK QcW QZ QbF Qap Qcc QaE QR8 QsY Qj8 QQ QbS QgB QoL Qab Qac Qag QiX Qj4 QN Qj3 QPe Qaw QcIi.
Import QbM Qew.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts")then Yar7 else YgW.
Local Example stable_keys:forallb(fun key=>forallb(Qah.entry_ok key(allowed key))(functions guestAst) &&
keeps_key key(allowed key) (Yh guestFn_ws_storage_root_of))stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YkTY(s t:S)r:
mapped s ->evaluate((Yh guestFn_ws_storage_root_of),s)=(r,t) ->
forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Run key I.
pose proof(proj1(forallb_forall _ _)stable_keys key I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed((Yh guestFn_ws_storage_root_of),s)(proj1 M)Checked _ _ Run).
Qed.
Import SourceSemantics Parameters.
Theorem YkT0 head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
let Cat:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Cat en ->Cat z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga)Run Cat PL O BA LowFloor FB SP NibOrder OriginHead Cen.
pose proof(proj1(proj1(proj1 Tables)))as RM.
destruct Layout as(ws & item & items & Work & _ & Placed & _ & Original & _).
pose proof(YkR o ws bs item(proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(YjS input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof RM as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(Ya8T input ctxt s0 k en z lower pl hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)
U P ltac:(lia)H Al ltac:(lia)SP Now(NibOrder nib Nib)Run Low Cap Sp)as(stop & Out).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
destruct Out as[_ Ptr Align Span _ Dom Byte Mem _].
refine(Ye3V head en z hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
M H Ptr Align Span Dom Byte(YkTY en z _ M Run)Before ltac:(lia)LowFloor O BA FB _ _ RM Cen).
- intros;apply Mem;lia.
- intros x[Early|(Small & BoundX & FrontX & _ & Nx)].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Mem;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct(Ya8T input ctxt s0 k en z lower x hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)
U P ltac:(lia)H Al ltac:(lia)FrontX Now(Nx nib(eq_trans OriginHead Nib))Run Low Cap Sp)as(next & OutX).
destruct OutX as[_ _ _ _ _ _ _ Keep _];apply Keep;lia.
Qed.
End QcJp.

Module Qdy9.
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
Import Qfm Qig Qcjs Qa6U QbOg QbGq QT QbJN Qah Qny Qcr QaSv Qan Qap Qbw QaU QaE QbjG QaL Qbws QHp Qa6T Qbk Qnp QaV QbOf QbOe QbOk QbOh QbOj Qbt2 QbCY Qbdo Qhn QY0 Q7H QhN QGS QdW Qh7 QbOd Qaf Qao Qs2 QJ QbOi QGH QHJ Qaa QN QaJO QG Qpj Qad QbU QpA.
Import Qa8B Qcj7.
Open Scope N_scope.
Local Opaque evaluate.
 
Theorem Yj61 input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue s ->
reached prologue s YgL head ->
YD head child -> YG child ->
w2n YF<=w2n bs ->YZz start bs ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(YgL,head)=(r,t) ->Yaf r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qa6T.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Qfm.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(Yc9 Yd6 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YgCe input ctxt s0 k st bs D InitAt Name)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YFO head(w2n a)).
{ refine(YbtH _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YN _ _ C _ _ Root)as Code.
refine(Ybd5 head t r(Yij a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yc16 head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qcr.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qcr.bodyof name=Qhn.bodyof name)by(unfold Qcr.bodyof,Qhn.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->
exists hp',Yo z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(Ycxp handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:YFO handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(Yn _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YKP p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(Ybgf input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qhn.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybwa head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YgL)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(Ybi7 input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(YbtI head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:YCV head h x pad)by exact RG.
assert(B:Qhn.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybv9 head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeI(Qhn.bodyof b2R)handler a).
{ refine(Ybn5 head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Ybnh name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YF<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.Qbws.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YbtD YaWA kzg_in head actual als art child a(proj1 kzg_check)YbtC M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yboc head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Ybvx head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(Ya5h input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(Ybxh head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YbvL head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(Ya5d input ctxt s0 k p head D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head)
(call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yam _ _(YFC _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YbuK head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold Ykl;lia. }
assert(Full:YeI(Qhn.bodyof name)handler a).
{ refine(Ybph head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qdy9.

Module QcJq.
Import Qcj9 Qa5r QaMV QcJp.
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
Import QIQ QaIN QRE QeH QY QT Qah Qvz Qba Qnl QQ QJ Qag Qov QmP QN QdY Qj3 Qad QaT.
Import Qab Qaj Qas QaP0 QaP1 Qb9 Qap QaV Qai QdW Qac Qao Qaa QG Qbg QaE.
Import QMx QaFT QaCL Qj7 Qa2 Qv3 QxN Qbo QZ.
Import QaM0 QeL Qv5 Q07 QkG QXv QlK Qko Qaf Qc5 Qd7 QeV Qcr Qbv.
Import Qa08 QaYU QQN QhN QcA Qcu Qau QfE Qc8 Qth Qae.
Import QacN QyV QaPh QbpI Qaht Qvg QcH Qf3 QaD QNd Qan.
Import Qcu6 Qtj Qdy9 Qa8B QbM Qew QLk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Local Definition stable:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false].
Local Definition allowed key:=if bool_decide(key=strlit "bs") || bool_decide(key=strlit "ts")then Yar7 else YgW.
Local Example stable_keys:forallb(fun key=>forallb(Qah.entry_ok key(allowed key))(functions guestAst) &&
keeps_key key(allowed key)YgL)stable=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Lemma Ygzy head cell dir floor packet limit input ctxt s0 k(p:S)child sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->
reached QG.entry_call start prologue p ->YD p child ->YG child ->
sourceBase<=w2n bs ->w2n YF<=w2n pl ->YZz start pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p(fun u=>Ready u /\G u)site(strlit "run_precompile")args.
Proof.
intros D start Sys(q & HeadPath)Root Ev Fr BaseBs Front Input PL Before After Low O BA FB G site args Here x b ls rt r y At(Init & Old)Enter Run Flow.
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


pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below;exact(Yj61 input ctxt s0 k p en child pl hp a r y D Root Visit A Fr Front Input Ptr Lim Above Below Run Flow). }
split.
- exact(YaPU pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr BaseBs site args Here x YgL ls rt r y At Init Enter Run Flow).
- refine(Ye3V head x y hp stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mx Ptr End Align Span Dom Byte _ Before ltac:(lia)Low O BA FB _ _(proj1(proj1 Init))Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)stable_keys key I0)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yao _ _ Closed(YgL,en)C Checked _ _ Run).
+ intros;apply Keep;lia.
+ intros a[Early|(Small & Bound & SP & Work & _)].
* destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* destruct(proj1(YcDh input ctxt s0 k sys q head a D Sys HeadPath)Work)as(Dig & Key).
exact(Yeug input ctxt s0 k p en child a hp a r y D Root Visit A Fr SP Key Dig Ptr Lim
(N.le_refl _)ltac:(lia)Run Flow).
Qed.
End Prologue.
End QcJq.

Module QcJr.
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
Import QIQ QMx Qbcg Qamx Qas QT Qah QeO Qel QfF Qce QZ QbF Qap QaE QbK QaV QQ QdW QJ Qac QN QdY Qaer QmS QwQ QhH Qae.
Import Qig Q3j QaGY Qaht QazL Qni QaD Qag.
Import Qtj Qpa QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(head:S) (bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Step:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Lemma YdYY(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y). Qed.

Lemma YgAQ(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
split;[change(mapped(Yl before));rewrite S0;exact(YP _ _ _ _ B Men)|].
exact(YdYY z before S0(Keep en z _ Site Entry B Logic.I)).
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
split;[change(mapped(Yl before));rewrite Res;exact(YP _ _ _ _ Hand Mst)|].
apply(YdYY u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop st u
Mst D Byte Keys _ _(YdYY z st Hst(Keep en z _ Site Entry B eq_refl))).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao(Yae true)allow _(Yh guestFn_frame_exception,st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia. }
destruct Pre as(R & Mb & Prev).
apply(YdYY last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop before last Mb D Byte _ _ _ Prev).
- intros;now rewrite G.
- now rewrite G.
- intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End QcJr.

Module Qdza.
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
Import QIQ QaIN QRE QeH Qvz Qba Qnl Qag Qov QdY Qj3 QaT.
Import Qaj QaP0 QaP1 Qb9 QaV Qai QdW Qac Qao Qaa Qbg.
Import QMx Qj7 Qv3 QxN Qbo.
Import QbpI QNd Qj8.
Import Qig QcH Qaht Qcur QbeE QaFT QcaT QbOX QbzR QaBF Q1H Qa63 Qvg Qas QY QT Qah Qa2 Qap Qf7 QaE QaD QdL QQ Qab QJ QmP QN Qaq QG Qad.
Import QZ Qtj Qbt0 QaCL QbM QlT Qeu QtA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Lemma Yj22 head cell dir low packet stop input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x ->
Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After PL BO(Pair & (Warm & Fields) & Early)Init Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Lay).
pose proof Lay as(Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Low.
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
assert(Bs:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
assert(Low:forall a,w2n a+8<=w2n fence ->memory y a=memory x a)by(intros;apply Old;lia).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a I;apply Old;exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a I). }
split.
- refine(YbbD x y bs pl rows n bo arr tx log buf cell dir msg fence first low _ hp top old fresh warm
Mx Pair Lay Stop Align Span Bs Ts _ _ Dom Byte Low LK).
+ exact(YbD _ _(Ybw(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
+ intros[].
* exact(YbD _ _(Ybw(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
* exact(YbD _ _(Ybw(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU x y msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg x y tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Prologue.
End Qdza.

Module QcJs.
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
Import QIQ Qa1W QMx QaNs Qamx Qas QeL QT Qah Qcr Qc5 Qj7 Qap Qko QaE Qaj QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag QXv Qaa QN QdY QG QlK.
Import QyV QaM0 Qaht QazL QaD.
Import QbPg Qdza Qtj Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(head:S)(buf cell dir:word 64)(low:N)(packet stop:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Q:=(Yase head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop).
Local Abbreviation Both:=(fun x:S=>Ready x /\G x).
Local Abbreviation Inv:=(fun x:S=>Ready x /\Q x).
Lemma Ygzu(x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y.
Proof.
intros E D B(Init & Old);split.
- exact(YaPV pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- refine(YdIJ head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop x y _ Old).
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma YgAp input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t) ->
(forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Before After PL BO Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YbMx as Check.
pose proof(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as Seed.
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first low packet stop)as HereQ.
assert(Pass:forall x,mapped x ->Both x ->Inv x)by(intros x Mx(T & H);exact(conj T(Seed x Mx H))).
assert(Back:forall x,Inv x ->Both x)by(intros x(T & H);exact(conj T(HereQ x H))).
apply Back.
refine(YtX prologue p Inv Ygzu YFt _ Mp _ Check p r z(reached_root _ _)(Pass p Mp Init)Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y1u f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;apply Pass;[exact(YP _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|exact(Move site x args b ls rt At Here Enter v y Body Good)].
- intros x b ls rt v y At Prev Enter Body Good;apply Pass;[exact(YP _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
exact(Precompile site args Here x b ls rt v y At(Back x Prev)Enter Body Good).
- intros x b ls rt v y At Prev Enter Body Good.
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
apply Pass;[exact(YP _ _ _ _ Body(path_mapped _ _ _ _ Mp At))|].
split.
+ exact(YcuW pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+ exact(Yj22 pre bs pl rows n bo arr tx log buf msg fence first head cell dir low packet stop input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F Before After PL BO
(HereQ _(proj2(Ygzu x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)))TablesX Body).
Qed.
End Prologue.
End QcJs.

Module QcJt.
Import Qcs Qdj.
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
Import QIQ QhC QS8 Qaht QazL QE0 QbO2 QbO1 QMx QbO0 QeD Qb9 Qvg QbYo Qas QY QT Qdd Qcr Qc5 Qj7 Qan QZ Qap QaE Qaj QaD QbK QQ QbZ Qab Qai QC6 Qaf QJ Qac Qaa QN QdY QG.
Import QcJk QcJq QcJr QcJs Qtj Qpa Qa8B QdZ Q1H.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma YifV head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first recipient ->
YD origin parent ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Gentry.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgAQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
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
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(Yffk head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(proj2(YgAp pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow Cut _
(Ygzy pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit Act Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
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
2:exact(proj1(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End QcJt.

Module Qcka.
Import Qcs Qdj.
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
Import QIQ QbTo Qb3M QSu QbYF QaDC QSv Qa09 QazL Qf3 Q1H QvN QyV QaRb Qb9 Qamx QbpI QDP Qah QiP QcO Qac Qad Qaw.
Import QhC QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW Qaht QE0 Q5W QeD Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg Qcc QFC QaD QQ Qa6 QbS Qab Qai QBe QJ QaW Qag Qaa QmP QN QkW QdY QG Qaz Qbl.
Import Qaj QV3 Qtj Qa8B QcJt QdZ Qni QbM.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yeld(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached Yz s YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\Yaw a ev rec /\Yaw z ev rec /\
Yn5 a ev rec /\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last.

Local Opaque evaluate guestAst Yi.
Theorem YfJ2 head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n YF<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yce s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 boot pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA boot))YaD ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->YZz boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yeld head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent & pr & _ & _ & _ & E0 & _)L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
unfold Yeld.
intros a z last ev rec ca sender sp m v(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior)Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqZ ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QV3.Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YmK s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ya1y s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yao key YagP _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);
destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yao(Yae true)YagP _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
pose proof(YifV z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB Ge0)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Mf:mapped final)by exact(YP _ _ _ _ Call(path_mapped _ _ _ _(path_mapped _ boot _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))Site)At)).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final last Mf _ _ _ _ _ Final).
- rewrite Dl,Df,(YbN _ _ _ _ At);exact(YbN _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
- intros;now rewrite(f_equal fst End:memory last=memory final).
Qed.
End Qcka.

Module Qdzb.
Import Qcs Qdj.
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
Import QJf QjB QhC Q2R Qcuw Qau2 QaNt QazK QAs Qb9 QCE Q8u Qas QT QU Qan Qp7 QaK Qaj Qvz QGB QaD QQ QbZ Qa6 Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qaz.
Import Qab Qtj Qpa Qcu6 QcIG QcjQ QPl QdZ QZ QY Qad.
Import QbDp QbTu QaCo QdL Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).

Theorem Yihi head cell dir floor packet stop input ctxt initial k sys d(s t:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->Yba boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygj bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 boot pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA boot))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj s t bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaN _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Yb1 s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya1 s g bs tx msg fence first E)as Pass.
pose proof(Yb2 s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ydpo input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K
(YcK s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(YcD s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb1 s u bs tx msg fence first)by
(intros X H;exact(proj1(Yxg z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru & Cu).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Ylm input ctxt initial k d _ u D Sd(Yn _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).

pose proof(Yffc input ctxt initial k head cell dir floor packet stop sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo L ca
D Sys(Yn _ _ _ _ _ _ Sub Visit)U P Get ltac:(pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Call Get);lia)
Floor Before After(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)
Arg(or_intror(Yb2 s g _ _ _ _ _ _(Ya1 s g bs tx msg fence first E)Key))
(YcK s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s g E Gs))as Gz.
assert(Gu:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u).
{ destruct Fresh as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Live as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MT & FH & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(Yg0c head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(YP _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)ltac:(lia)ltac:(lia)BA FB _ _ _ Live Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(ReadZ:Yqj s z bs tx msg).
{ refine(YyU s g z bs tx msg(Yx8 s g bs tx msg E)_).
intros Reads.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Call Get).
exact(proj2(YbZT g input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D(Yn _ _ _ _ _ _ Site Visit)U P(proj1 Tg)Arg
(or_intror(Yb2 s g _ _ _ _ _ _(Ya1 s g bs tx msg fence first E)Key))
Floor Get ltac:(lia) (conj Reads(fun _ _=>eq_refl)))). }
assert(ReadU:Yqj z u bs tx msg).
{ destruct Frame as[Ptr Hp _ Span0 _ _ Dom Byte Old].
destruct Live as(h & old & fresh & warm & Lay).
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(Yb2p z u bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Hp(proj1 Span0)Dom Byte _).
intros q InQ;apply Old;exact(Ysq z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q InQ). }
enough(C:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last /\Yqj u last bs tx msg).
{ split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t End(proj1 C)).
- exact(YyU s z t bs tx msg ReadZ(YyU z u t bs tx msg ReadU
(YyU u last t bs tx msg(proj2 C)(Yx8 last t bs tx msg End)))). }
refine(Ydc7 input ctxt initial k head u last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ca v
D M0(Yn _ _ _ _ _ _ Site At)Gu _ PL Before After Out BA FL Order
(or_intror(Yb2 s u _ _ _ _ _ _ Pass Key))A Body).
destruct Ru as(prior & (rn & State) & Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
Qed.
End Qdzb.

Module Qdzc.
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
Import QdV QaA QaB QlV QcH QJf QjB QhC QbjS Qa6Q QaV2 Qb9 QCE QTB QY QT Qah QU QqH Qqa Qp7 QaD QQ Qac Qag Qayq QN Qaq QdY Qar Ql2 Qmd QaO Qad Qbm QaT Qav Qae.
Import Qtj Qpa QaV5 QaUw Qa5t Qas Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Theorem YjCm {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya s(strlit "addr")addr ->Yb4 s bs tx msg fence first addr ->
G s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G Map Ready Addr Safe Gs Run.
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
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
pose proof(Yajc s bs tx msg fence first addr created_row hp row Safe Member eq_refl Cell Ptr(proj1 Live))as Query.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin(empty_locals mid)Exit).
refine(YbUm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Yv row)addr(n2w 1)value
Me(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Gs)
_ _ T K V Body).
- right;exists created_row;split;[exact Member|split;[do 3 right;now left|exact Ce]].
- exists hp,row;exact(conj Pe(conj eq_refl(conj(YhL s en hp row Entry Live)(or_intror Query)))).
Qed.
End Qdzc.

Module Qdzd.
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
Import QdV QaA QaB QlV QcH QJf QjB QhC QbjS Qa6Q QaV2 Qb9 QCE QTB QY QT Qah QU QqH Qqa Qp7 QaD QQ Qac Qag Qayq QN Qaq QdY Qar Ql2 Qmd QaO Qad Qbm QaT Qav Qae.
Import Qtj Qpa QaV5 QaUw Qa5t Qas Qcd.
Import QaFG QaYW QbYt QaG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdR 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Lemma YjCn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yqj s t bs tx msg.
Proof.
intros Map Ready Final Addr Run.
refine(YeZR s t bs pl rows n bo arr tx log builder msg fence first(proj1 Ready)Final _
(proj1(evaluate_invariants _ _ _ _ Run))).
rewrite created_mark_shape in Run.
destruct(YaB created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YoG in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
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
refine(YakT s en _ bs tx msg(YaoB s en bs tx msg Entry)_).
refine(YakT en fin _ bs tx msg _(YaoB fin(empty_locals mid)bs tx msg Exit)).
refine(YdHZ en fin bs pl rows n bo arr tx log builder msg fence first created_row _ value
_ Member ltac:(discriminate)ltac:(discriminate)Ce Me T _).
- exact(proj1(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Entry)(f_equal memaddrs Entry)(f_equal be Entry)Ready)).
- left;exists addr,(n2w 1);auto.
Qed.
End Qdzd.

Module Qdze.
Import Qcs Qdj.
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
Import QJf QjB Qau2 QbYm QzY QcaV Qa8s QaRb QaJT QCE Q8u Qvg Qas Qp7 QaK Qaj QGB Qcn Qac QdY Qaz.
Import QY Qr2 QbGR Qtj Qa9K Qa4q Q9Y QT QU Qan Qap Qnl QaD QbY QQ Qa6 Qai QJ Qaa QN QG QdZ.
Import QbwS Qb3F QGw Qb9.
Import QaAp.
Import QhC.
Import QbKl Qb3G Qb3H Qab Qcuj.
Import Qdzb Qdzc Qpa.
Import Qdzd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlzT head cell dir floor packet stop input ctxt initial k sys d(s z:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->Yb4 s bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->Yba boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Ygj bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 boot pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA boot))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Yqj s z bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F)L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(Yn _ _ _ _ _ _ Path Del)as Da.
pose proof(Yn _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(YcK x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(YcD x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(Ylm input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(YcLu bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(YbpY input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd(Yn _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ycsf c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(Yb2 c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(Yn _ _ _ _ _ _ Path Inc)as De.

pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s a A Gs)as Ga.
assert(Clear:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b /\Yqj a b bs tx msg).
{ refine((fun eff=>conj(proj1(proj1 eff))(proj2(proj2(proj2(proj2(proj2(proj1 eff))))))) (Yeh7 input ctxt initial k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret
D Ma Sa Ga _ PL Before After ltac:(lia)BA ltac:(lia)Order Done _ _)).
- destruct Ra as(prior & (rn & State) & Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
- intros x y Mx Gx Lx Key Ev.
exact(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order Key Ev).
- intros x y r tab q Visit _ Gx Lx Sl T Key Ev.
exact(Ycih boot head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
M0 Gx Lx PL Before After Out BA FL Sl T Key Visit Ev). }
destruct Clear as(Gb & Rb0).
pose proof(YjCm head c v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ca rv Mc Tc Arg Kc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b c B Gb)Mk)as Gv.
pose proof(Yihi head cell dir floor packet stop input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
L0 PL Out BA FL Nib OriginHead SP FB(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v e E Gv))as(Gf & ReplayE).
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop f z F Gf)|].
refine(YyU s a z bs tx msg(Yx8 s a bs tx msg A)_).
refine(YyU a b z bs tx msg Rb0 _).
refine(YyU b c z bs tx msg(Yx8 b c bs tx msg B)_).
refine(YyU c v z bs tx msg(YjCn c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc(proj1 Tv)Arg Mk)_).
exact(YyU v e z bs tx msg(Yx8 v e bs tx msg E)
(YyU e f z bs tx msg ReplayE(Yx8 f z bs tx msg F))).
Qed.
End Qdze.

Module QcJu.
Import Qcs Qdj.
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
Import QJf Q3j QjB QhC Qa8s QcuB Qaht Qh0 Qf3 QvN QCE Q8u Qvg Q8y QDP Qas QT Qan Qp7 QaK Qbg QaD Qa6 Qai QJ Qac QN QdY QG Qaz Qad Qbl.
Import QQ Qdze Qtj Qpa QdZ.
Import QbDp QdL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YewL head cell dir floor packet stop input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(Yh guestFn_start_child)en ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first ca ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->Yl t=Yl z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 boot pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA boot))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->mapped a ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj a t bs tx msg.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old L0 PL Out BA FL Nib OriginHead SP FB Ga Ma.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws & item & L & Work & PW & Placed & LL & Ca & Gap & Ra).
destruct(YkR a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(YbN _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
assert(Pre:Yqj a en bs tx msg).
{ pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & _ & Max & _).
refine(Yb2p a en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay _(N.le_refl _)Dom Byte _).
- unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H.
- intros q I;apply Outside.
pose proof(Ysq a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I).
change(w2n hp<=scratchStart)in Max;lia. }
enough(TracePost:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Yqj en z bs tx msg).
{ split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t End(proj1 TracePost))|].
exact(YyU a en t bs tx msg Pre(YyU en z t bs tx msg(proj2 TracePost)(Yx8 z t bs tx msg End))). }
refine(YlzT head cell dir floor packet stop input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(YiR boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace L0 PL Out BA FL Nib OriginHead SP FB _).
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a en Ma Dom Byte _ _ _ Ga).
+ intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
Qed.
End QcJu.

Module Qckb.
Import Qcs Qdj.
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
Import QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW QE0 Q8y Qgg Qbg QFC QBe QaW Qag QmP QkW Qbl.
Import Qcka QcJu Qtj Qpa QdZ.
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yelo(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YaqG y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Yb4 after bs tx msg fence first ca ->
Yn5 after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
Q after ->YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit y /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YfKm head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
Yeld head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yelo head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Next. unfold Yelo.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ga.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(YbW6 a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(YafB a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YaNj en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(Ycog input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(YewL head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(YaAu en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z y E Gz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yei z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit last y(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ Gz).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qckb.

Module Qdzf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qd6 Qbe Qh1 Qaa3 QDj QaDU QPb QKJ Qaqy QaHz QR9 QWK QaAo Qxq Qxl QY QT Qnv Qel QcK QZ Qap QbV Qbu QbQ QhE QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab Q3J Qao QJ Qbv Qag QbA Qj6 QN Qam Qaw.
Import Q6R QUu QahJ Q7p.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Import QLy.


Import Qbih Qaxv Qae Qaa Qbg Qad QU.

Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).

Definition YjBX:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached root h(panLang.Call(Some(None,None))f args)en ->
mapped x ->R x ->Yo x hp ->w2n(Yaa hp size)<=w2n Yy ->
(w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yaa hp size)) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(Yaa hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->
QJ.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.

Lemma output_quiet k size f args:fills_output k size f args=true ->Yeu f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;
apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.

Lemma YjBY:mapped h ->YjBX ->Y1H root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call x(strlit "alloc")[panLang.Const size]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
2:{ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yjh(b,set_locals ls(dec_clock x))(proj1 Mx)
(Yrw x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(Sh & Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in *.
set(call:=panLang.Call(Some(None,None))f args)in *.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as <- <-.
match goal with |-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _)end.
injection A as <-.
assert(Fd:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u size v(proj1 Mx)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None /\R mid).
{ assert(Good:YaU out)by(destruct out;[injection Run as <- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as <- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as <- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as <- <-;contradiction].
- destruct(negb _)in Write;[injection Write as <- <-;contradiction|].
injection Write as <- <-;split;[reflexivity|].
match goal with |-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _)end.
refine(Step k size f args x hp en p l sh val z Fill AtC Mx Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yjh(p,set_locals l(dec_clock en))(proj1 Men)
(Yrw en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> & I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End Qdzf.

Module Qdzg.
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
Import QDj QaNt Qbru QPl QvN Qaf6 QWp QSD Qbdw Qaxv QKJ QUK Qvg Qas Qqa Qan Qap QbQ QaD QQ QN Qaw Qae.
Import QbPg Qcu4 Qtj Qdzf Qcbo Qab QZ QY Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses(Fr:YG ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YF<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Q:=(Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem YifR h early second:
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
mapped h ->YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
Y1H(creation_cut early second)h(fun x=>
((Ykc s x bs tx msg fence first ev rec watch /\
(Has x /\Q x) /\Yux s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
YjB bs pl rows n bo arr tx log buf msg fence first x /\Yk1 s x ev msg) /\
Yab x ev /\Y7 x) /\record_words s x rec).
Proof.
intros SP PL FL O BA FB M Steps;apply(YjBY _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit Mx(((W & (Lx & Qx) & Rest) & Bg) & Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yaa hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YaNn early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(Yc7 x hp q H Q)as ->;exact Bound. }
destruct(YbZw s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
assert(Mz:mapped z)by exact(YP _ _ _ _ Run(path_mapped _ _ _ _ M Visit)).
refine(conj(conj(conj Wz(conj(conj _ _)RestZ))BgZ)Rz).
- exact(Yeve bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx).
- apply(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z Mz).
destruct Out as[Ptr EndU Al Span Keys Dom Byte Old _].
refine(YhrL head start x z hp _ bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
Mx Ptr EndU Al Span Dom Byte _ Before ltac:(lia)FL O BA FB _ _ _ Lx
(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Qx)).
+ intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ intros;apply Old;lia.
+ destruct Lx as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H0 & _ & _ & BT & TF & FM & MT & FH & _) & _) & _).
pose proof(Yc7 x hp p Ptr H0)as ->;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct Lx as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H0 & _ & _ & BT & TF & FM & MT & FH & _) & _) & _).
pose proof(Yc7 x hp p Ptr H0)as ->;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Prefix.
End Qdzg.

Module Qdzh.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QLy QhC QJ3 QWp QarQ QSD Qbgm Qaw8 QeD Qa5C Qamx QaAU QUK Qvg Qas QY QT QU Qkb Qan Qap Qaj QaD Qhk QUu QQ Qa6 QOR Qab Qai Qao QJ QaW Qcn Qac Qaa QN QG Qam.
Import QbOU QbYi Qpa Qtj Q8y QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yic6 head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yl h=Yl s ->
YjB bs pl rows n bo arr tx log buf msg fence first s ->Ycx bs tx msg fence first s ev ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->
QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run PL O BA Low SP Nib OriginHead LayoutX Gx.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr /\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YaQI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YXZ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN YiY _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:YdQ en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YbbC input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+ assert(Held:Yb4 en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YkJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(YbOl input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)
as(ws & it & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End Qdzh.

Module QcJv.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qca2 Qbrv QLy Qcbo QbKc Qbru Qf3 QvN Qaf6 QWp QSD Qaxv Qbgm QeD QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QDP Qas QY QT Qah Qkb Qau Qel Qb8 Qan QaK Qap QbQ Qaj QaD QhE QawO QbY QUu Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa Qjr QN QG Qaw.
Import QbPg Qdzg Qdzh QcJl Qpa Qtj QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YekS head cell dir floor packet stop input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->
reached main sys Yz d ->
reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yl h=Yl s ->
evaluate(Qaxv.creation_cut early second,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target SP Nib OriginHead PL FL O BA FB Gs.
pose proof(YdIJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite <-H;exact Mh).
assert(Out:YaIV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YbBV s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor Ybdd Ybdc).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(Yam _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yam _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold YbY;rewrite A,B;exact Scratch.
}
pose proof(YifR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head cell dir floor packet stop h early second SP PL FL O BA FB Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx & Qx) & T);exact(conj(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(HereQ pre(proj2 Lp)). }
refine(YaTR s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(conj(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)(SeedQ h Mh(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\YJ q f args).
{ destruct early;[exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(YbBH s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YbNc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(YpK s x z rec Rx W)|].
split.
2:{ exact(SeedQ z(YP _ _ _ _ Body(path_mapped _ _ _ _ Mh Visit))
(Yic6 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body PL O BA FL SP Nib OriginHead(proj1 Lx0) (HereQ x(proj2 Lx0)))). }
destruct(proj1 Lx0)as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgN YiY _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YP _ _ _ _ Body Mx)
(Ye62 head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End QcJv.

Module Qcbs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j QvN QaGY Qvg Q8y Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qni QiU QN Qay Qae.
Import Qtj Qpa QbM.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeD6(head s u:S)op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let Q:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t)) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t(set_locals(locals s)z)Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t entry Fin Layout)as Qe.
destruct(YhF t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev & Cur & Empty & _).
destruct(YsT entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last u End).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry last Mz Dom Be Keys _ _ Qe).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao(Yae true)allow _(Yh guestFn_frame_exception,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia.
Qed.
End Qcbs.

Module Qckc.
Import Qlj.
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
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD Qaxv QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import Qbr Qtj Qpa QcJv Qcbs QdZ.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YekR(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Ycx bs tx msg fence first s ev ->
Yn5 s ev rec ->
(exists tail root stack,YaK s ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid y r ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YzL s pre ev rec ->Yek bs tx msg fence first pre ->Q pre ->
evaluate(Yby,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybjj en mid ev bs tx msg fence first o ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y).

Theorem YfJC cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
Ya9 start pl ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
YekR head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields)Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD6 head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Yckb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaU result ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(YekS s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(YjS input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YO0 h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Catalog y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre y Y(Catalog pre None Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YhF pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YM9 _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qckc.

Module QcJw.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QDj QbJ9 QaPZ QhC Qf3 QaeS QvN QJ3 QWp QarQ QbjQ QeD Qa5C Qamx Qvg QDP Qas QT QU Qke Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QgR Qai QJ QaW Qac Qaa QmP QN QG Qa7.
Import QbM QbOU QbYi Qpa Qtj Q8y QdZ Qab.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YelJ head cell dir floor packet stop input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys Yby en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yl pre=Yl en ->Live ev rec a pre ->YHA en x ev ->
reached Yby en(Yh guestFn_get_account)g ->
Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post PL O BA FL SP Nib OriginHead Gpre.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:YHA pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold YHA;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YbcE s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
assert(Gg:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop g).
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre g
_(proj1(proj2 Frame))(proj1(proj2(proj2 Frame)))_ _ _ Gpre).
- change(mapped(Yl pre));rewrite E;exact(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Site)).
- intros key _;unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs key) (proj1 Frame)).
- unfold g;cbn[globals set_locals dec_clock];exact(f_equal(fun gs=>FLOOKUP gs(Yae true)) (proj1 Frame)).
- intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Ypy;[exact Fr|cbn in I;intuition lia|lia]. }
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z post eq_refl).
pose proof Le as((_ & ((R & _) & _) & (Ix & _) & _) & _).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YbbC input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P Gg PL Before ltac:(lia)O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
+ assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns Rt.
refine(Yiz en g _ _ _ _ _ _ Rt(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;intuition lia|lia]. }
destruct(YkJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(YbOl input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P Gg _ PL Before After O BA FL SP Nib OriginHead Kp Kb Addr Run(N.le_trans _ _ _ Time T))).
destruct Layout as(_ & _ & items & _ & _ & _ & _ & _ & _ & Seed).
destruct(R items Seed)as(prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End QcJw.

Module Qcu7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaVk QZi QUL QaeS QWp QarQ QKJ QbpS Qvg Q8y Qas QT QU Qke Qb8 Qap QaD Qa0 QQ Qab QJ Qac Qag QbA Q9n QaR QN Qa7.
Import QcJm Qpa Qtj QbpT.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem YijK(start x t:S)ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya x(strlit "contract_address")ca ->
Ywu x(Y8(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(Ys4,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n log<=floor ->w2n log<=w2n arr+128 ->G x ->G t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga)Write Layout Low O Gx.
destruct(YjR x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_ & _ & _ & _ & Cell).
unfold Ys4 in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")Ynr p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[Ynr extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z(set_locals(locals x)z)eq_refl).
exact(Ye7e head x z ev Ynr p l sh val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet limit
Before Low O ltac:(lia)M Fr(proj1(proj1(proj1 Cell)))Lx Enter Body(ex_intro _ ca(conj Arg Safe))Gx).
Qed.
Definition YfAU(start:S)kb(post last:S)ev rec ca o:Prop:=
exists u w final,
reached after_sender post Ygs u /\Yl u=Yl post /\
evaluate(Ys4,u)=(None,w) /\reached after_sender post Y9J w /\
Ya w(strlit "contract_address")ca /\Live ev rec(ev+n2w 112)%w w /\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
G w /\record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,YZ w bs tx msg fence first owns /\owns ca 24) /\
evaluate(Y9J,w)=(o,final) /\Yl last=Yl final.

Theorem YeVQ(start:S)kb(post last:S)ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya post(strlit "contract_address")ca ->Ywu post(Y8(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,YZ post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YaqI post last o ->w2n log<=floor ->w2n log<=w2n arr+128 ->G post ->YfAU start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm Low O Gp.
destruct(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yhv _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Ywu u(Y8(memory u)ev 168)ca).
{ change(Ywu(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _(conj _ Rest)))))))).
all:pose proof(YiR start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
- exact(Ydp2 s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
Lu0).
- exact(YijK start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Low O
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit post u Eq Gp)).
Qed.
End Loss.
End Qcu7.

Module Qdzi.
Import Qcs Qdj.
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
Import Qbe QDj QaV9 QWp QarQ QctR Qvg Qap Qaj Qa6 QOR Qag QmP QaR.
Import Qi7 QbL QaB QYd Qr2 Qtj QbJ1 Qct8 Qao2 Qpa QCE Qcp Qas QT QU QaZ9 Qau Qan QuV QaD Qlj QMX QQ QbZ Qc2 Qab Qai QbN QJ Qac Qe4 Qgh Qnu Qaa QN QoD QG QdZ.
Import QaW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.
Theorem YkKq head cell dir floor packet stop input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->G en ->G z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns & R & Own)Live Run G PL O BA Low SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:YZ x bs tx msg fence first owns)
by(exact(Yiz en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YST x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk & Bk).
assert(Gy:G y).
{ refine(Ye0v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
main sys(path_mapped _ _ _ _ M0 Sys)_ x y target _ At
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Ge)
Tk Bk eq_refl B).
intros x0 y0 rv AtW Gx Read0.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x0 D Hit)as(bs' & nib & BG & Nib0 & _).
pose proof(YjS input ctxt s0 k sys after_block_read x0 D Sys AtW)as Eq.
pose proof(YaN _ _ _ _ AtW)as Cut;rewrite Read0 in Cut;cbn[snd]in Cut.
exact(YcIw input ctxt s0 k lower head x0 y0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D M0 Hit U P Gx PL Before ltac:(lia)O BA Low SP Nib0(Nib nib(eq_trans(eq_sym Eq)Nib0)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib0))Read0 ltac:(lia)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
lazymatch goal with |- G ?fin => apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last fin eq_refl)end.
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y last My Dom Byte _ _ _ Gy).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)).
Qed.
End Qdzi.

Module Qckd.
Import Qcs Qdj.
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
Import QDj QaKI QZi QbpT Qf3 QaeS QvN QWp QarQ Qcav Qcjz Qamx Qvg QDP Qas QT QU Qfq Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
Import Qpa Qtj Qcu7 Qdzi QdZ.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition Yegq(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YRv v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat v /\(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YRv,v)=(o,final) /\Yl last=Yl final.

Theorem YeVM input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YfAU s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yegq start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & Gw & _ & High & (owns & R & Own) & Run & Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(Ycz5 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ycy8 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR w ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yqz en z ws bs).
{ exact(Yc5V ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z v eq_refl).
exact(YkKq head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Gw)).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(Ycz s ev rec St)Q))).
- exists more;exact(conj(YgR z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qckd.

Module Qcke.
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
Import Qa5x QPY QZi Qbum QRK QaXW QWp QaEJ QPW Qvg Qas QY QU Qap QWz QaD QQ QgR Qab QJ Qac Qaa QaR QN.
Import QaKI Qtj Qckd QbeP QbTC.
Import QaEf QbGU.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition Yegs(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFg v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YFg,v)=(o,final) /\Yl last=Yl final.

Theorem YgK8 start kb post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yegq s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Cat v /\reached after_sender post YRv v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yvh ev rec v last /\refund_path v last /\Yrj v last ev) \/
Yegs start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v & final & At & Key & L & Lv & Cv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Cv(conj At(conj Rec(conj Fields _)))))).
assert(Back:Yvh ev rec v final).
{ refine(YaQW ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto. }
split.
{ exact(YvY ev rec v final last Back(YIL ev rec final last Exit(proj1(proj1 Back)))). }
split;[exact(refund_trans v final last(Yaf0 v final ev Fr(conj G(conj D(conj B W))))(YAR final last Exit))|].
refine(YaI2 v final last ev _(Ya64 _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(Ybmx orig v b t m f i ev cont a Frame Space Away v final G D B _
(conj Watch(YAR v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[Yjf List.In]in *;tauto.
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YPc post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(YWA start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YbNJ head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ M At)Cv(Yaf0 v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qcke.

Module QbTF.
Import Qcs Qdj.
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
Import QDj QaV9 Qf3 QvN QWp QarQ Qa9H Qa5C Qvg QDP Qas QT QU Qan Qap Qaj QaD QQ Qa6 QOR Qab Qai QJ QaW Qac Qag Qe4 Qaa QaR QN QG.
Import QbYi Qpa Qtj QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem Yiqf head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
let Cat:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Cat en ->
exists x last,Cat x /\reached(Yh guestFn_account_deployable)en deploy_checks x /\Ya x(strlit "addr")target /\
Held x /\C x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns & R & Own)Live Run Cat PL O BA LowFloor SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Y8T input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Cm:Cat mid).
{
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST e bs tx msg fence first target
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk & Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaN _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
refine(proj1(YbOl input ctxt s0 k lower sys head e mid bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address lo target value
D M0 Sys At U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit en e eq_refl Ge)_ PL Before After O BA LowFloor SP Nib OriginHead Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))).
destruct Layout as(_ & _ & items & _ & _ & _ & _ & _ & _ & Seed).
pose proof Le as((_ & ((Rows & _) & _) & _) & _).
destruct(Rows items Seed)as(prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base]. }
exists x,last;split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit mid x eq_refl Cm)|].
refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YgR mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR en ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST e bs tx msg fence first target
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk & Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaN _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Yak1 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End QbTF.

Module Qcu8.
Import Qcs Qdj.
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
Import QDj Qa5x QPY QZi QbeP QbG8 QbX2 QaeS QWp QarQ Qvg Q8y Qas QY QT QU Qke Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
Import Qtj Qpa Qcke QbTF QdZ.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition YfAo(start:S)kb(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\Ya x(strlit "addr")ca /\
Live ev rec(ev+n2w 112)%w x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat x /\(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit /\reached after_sender post gc_t2 z /\
Ya z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YeVN input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yegs s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
YfAo start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Cw & Rec & Fields & (owns & R & Own) & Run & Exit)PL O BA LowFloor SP Nib OriginHead.
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Yiqf head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Q8y.YiR start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read PL O BA LowFloor SP Nib OriginHead
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Cw))
as(x & exit & Cx & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YPc w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj Cx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qcu8.

Module Qcu9.
Import Qcs Qdj QaMV.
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
Import QDj Qa5x QPY QZi QaV9 Qbxa QbX3 QbYp Qf3 QaeS QvN QWp QarQ QbX4 Qamx Qvg Qbdv QDP Qas QY QT QU Qke Qb8 Qan Qap QaD QQ QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qa7.
Import Qtj Qpa Qct8 Qcu8 QcJp QdZ.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition YfAp(start:S)kb(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\Ya z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec(ev+n2w 112)%w z /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat z /\(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,YZ z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem YeVO input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
YfAo s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
YfAp start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & CatX & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End)PL O BA LowFloor FB SP Nib OriginHead.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>Cat u /\C u /\Hold u /\Yqz x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(Ca & I & H & Band & Keep).
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit a b E Ca)|].
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by(split;[exact CatX|];exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Cm & Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(Yck0 ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(YgTW head m y bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first ca r
(path_mapped _ _ _ _ Mx Mark)Cm Kb Km Write)as Cy.
assert(Oy:Ok y)by(split;[exact Cy|];exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(Ca & La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(Yc65 ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YkT0 head cell dir floor packet limit input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read PL O BA LowFloor FB SP Nib OriginHead Ca)as Cb.
exact(Move b exit Eb(conj Cb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Cz & Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YPc x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj Cz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qcu9.

Module Qckf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrA Qbun Qa5x QPY QZi QbeP QFO QWp QeD QaEJ Qvg Qas QY QT QU Qap QaD QQ Qab QJ Qac Qaa QaR QN.
Import Qtj Qcu9 QbTC.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition YegA(start:S)kb(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\Ycv bs tx msg fence first en addr /\
Live ev rec(ev+n2w 112)%w en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat en /\(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YeVP start kb(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YfAp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
YegA start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Cp & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YawX u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(YPc p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re & Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YWA start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 p en ev Fr G)Stored)as Storage.
pose proof(YbNJ head p en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Cp
(Yaf0 p en ev Fr G)ltac:(now rewrite(proj1 G)))as Ce.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Yk7 bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj Ce(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qckf.

Module Qc21.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QDj QhC QE0 QPl QbJ7 Qf3 QaeS QazK QvN QJ3 QWp QarQ QeD Qb9 Qa9H Qa5C QbrB Qamx Qvg QDP Qas QT QU Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QOR Qai QJ QaW Qac Qag Qaa QaR QN QkW QG Qad Qa7.
Import QY QZ Qtj Quw QcIG Qpa Qcu6 QdZ Qab.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem YfAC input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Cat x ->
exists u last v,Cat u /\
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Ycv bs tx msg fence first u addr /\Live ev rec a u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns & R & Own)Run PL O BA LowFloor FB SP Nib OriginHead CatX.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\YeG g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Key.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(YkJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(YaDJ input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(YfL g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yb4t x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(YgR x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgF z u _ _ _ _ _ addr Keep).
apply(Yk7 bs tx msg fence first g z addr Preserve).
exact(YgF x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode). }
assert(Cu:Cat u).
{
pose proof Layout as(_ & _ & catalogItems & _ & _ & _ & _ & _ & _ & Seed).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows catalogItems Seed)as Rg.
destruct(Y16 g bs pl rows n bo arr tx log buf address msg fence first lo catalogItems Rg Ix Fields Links)as(Tables & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
pose proof(Yffc input ctxt s0 k head cell dir floor packet limit sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo catalogItems addr
D Sys Path U P Get(N.le_trans _ _ _ Time T)Floor Before After Tables Addr
(YgF x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode)Rg
PL O BA LowFloor SP Nib OriginHead(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit x g E CatX))as Gz.
destruct Out as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
pose proof(proj1 Iy)as RM.
pose proof RM as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MT & FH & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(Yg0c head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(YP _ _ _ _ Get(path_mapped _ _ _ _ M Visit))Ptr EndU Al Growth Dom Byte _ Before ltac:(lia)LowFloor O BA FB _ _ _ RM Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yqz g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaVI input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+ pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(YkJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(Yak1 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v;split;[exact Cu|].
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qc21.

Module Qcva.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLW Qel QhE QZ Qap Qb8 Qk5 QY.
Import Parameters.
Import QbTD QaEf QDj QWz QWp QSD QdN QnJ QaEJ Qni Qas QdO.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcj8 Qafz QbTv Qpa Ql3 Qfq Qcf QaE QdY QaSB QlT QcK QbA Qazm Qcj.

Lemma Ygsh(origin u t:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
let builder:=BuilderKeyBuffer buf in
YG ev ->w2n rec+104<=w2n ev ->
YeQ origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u ->
Ybu t bs pl rows n bo arr tx log builder msg fence first ->
Yaw t ev rec ->
(forall q,scratchStart<=w2n q ->memory t q=memory u q) ->
Ybx t msg ->Yqj u t bs tx msg ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros builder Fr Gap Live(Tables & _)St High Order Re.
pose proof(Ycz t ev rec St)as Lo.
pose proof(Yb5G origin u bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Lo Gap Live)as Joint.
destruct(Re(YPm u bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Keep).
refine(YcxP t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Lo Gap(proj1 St)_).
destruct Live as((_ & (_ & aa & ak & _ & _ & A & B) & _) & _).
assert(E:forall i,i=168 \/i=176 ->Yj t ev i=Yj u ev i).
{ intros i I;apply High;destruct Fr as(L & H & _);change scratchEnd with 2965299200 in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybf;unfold Y8 in *;unfold Yj in E,Keep;split;rewrite E,Keep by auto;assumption.
Qed.

Lemma YkFD(pre t:S)bs pl rows n bo arr tx log builder msg fence first ev rec:
Yaw pre ev rec ->
Ys1 bs pl rows n bo arr tx log builder msg fence first pre ->
Yrj pre t ev ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros St(Tables & c & r & aa & ak & Fr & Low & Gap & (E & R & _) & Linked)Tail.
pose proof(proj1 St)as(E0 & R0 & _);unfold YD in *.
rewrite E0 in E;injection E as <-;rewrite R0 in R;injection R as <-.
pose proof(YdRh pre t ev rec 168 bs tx msg fence first Fr Gap St(or_introl eq_refl)Tail)as(A & New & Path).
pose proof(proj1(YdRh pre t ev rec 176 bs tx msg fence first Fr Gap St(or_intror eq_refl)Tail))as B.
destruct(Yc4W pre t Path)as(D & Byte & K).
pose proof(YaJZ pre t Path)as Keep.
assert(Keys:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(YQG pre t _ _ _ _ _ _ _ _ _ _ _ _ Tables Keys D Byte Keep).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj(proj1 New)_)))).
exact(Yx2 pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i[->| ->];assumption)).
Qed.
End Qcva.

Module QcJx.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGw QIQ QZi QbrM Qaht QazL QE0 QFO Qcbq Qcbr QPb QWp QbKf QeD Qb9 Qvg Q8y Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG Qaz.
Import Qtj Qpa Qckf Qc21 QcjQ QdZ.
Import QnJ Qcva.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition YhWA(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,Cat after /\ Ys1 bs pl rows n bo arr tx log builder msg fence first after /\
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem YgK3 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YegA s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
exists hit,YhWA start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Ce & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YfAC s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)
as(u & t & v & Cu & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(Ydbd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT & Step).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t /\Yqj u t bs tx msg).
{ refine(Ydc7 input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_ & _ & items & _ & _ & _ & _ & _ & _ & (prior & (rn & State) & Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct & Reads).
exists hit,u,after,stop,addr;split.
{ exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y1Q bs pl rows n bo arr tx log builder msg fence first t after E
(Ygsh s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split;[exact(YiR start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPb.Yk5(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End QcJx.

Module QcJy.
Import Qlj.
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
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD Qaxv QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import Qbr Qtj Qpa QcJv Qcbs QdZ.
Import QaDT QaSC.
Import QnJ QbTD Qcu3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YelB(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Ycx bs tx msg fence first s ev ->
Yn5 s ev rec ->
(exists tail root stack,YaK s ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid y r ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->
record_words s pre rec ->YzL s pre ev rec ->Yek bs tx msg fence first pre ->Q pre ->
evaluate(Yby,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybjj en mid ev bs tx msg fence first o ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.

Theorem creation_dispatch_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
Ya9 start pl ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
YelB head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields)Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEa s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,Yh(Yaz op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Yckb s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaU result ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(YekS s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(YjS input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YO0 h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & _).
pose proof(Yb5G s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exact(conj(proj1 Jy)(proj1(proj2 Jy))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(Yb5G s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
exact(Y1Q bs pl rows n bo arr tx log builder msg fence first pre y Y(conj(proj1 J)(proj1(proj2 J)))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YjR s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.Ydg in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(YbXa s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E)
(YM9 _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcJy.

Module QcJz.
Import Qcs Qdj.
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
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Import Qtj Qckb Qckc QcJw Qcu7 Qckd Qcke Qcu8 Qcu9 Qckf QcJx QbTC Qah QbM Qew QdZ.
Import QnJ Qcva Qcj8 QbGU Qcut QcJy.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yels(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
Yh(Yaz op)=creation_body second ->
reached Yz s(creation_body second)h ->Yl h=Yl s ->
evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->
YaqG y r stop o ->reached(creation_body second)h(nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaw after ev rec ->
Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->
Ya after(strlit "contract_address")ca ->Yb4 after bs tx msg fence first ca ->
Yn5 after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaK after ev rec tail /\nested_frames root stack((ev,rec)::tail)) ->
Q after ->YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.

Theorem Yih5 head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->Yels head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YelB head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YelB.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail & root & stack & Chain & Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Ycj9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YelJ s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(Ygcv _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YdRi s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost
(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YaT9 h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
pose proof(YeVM s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(YeVQ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YgK8 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Gv & ToV & Rec & Handles & Reject & Path & TailR)|Deploy].
{ assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YdRi s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv
(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(YeVN s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YeVO s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YeVP s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YgK3 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Gaft & ReadA & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YkFD after y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec St ReadA
(creation_packet_exit u en mid y after last ev r Me F Out Exit
(YaI2 after stop last ev(YfFu after stop ev o Ma Flow RunA)
(Ya64 _ _ _ Final)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ya3p _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
+ intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YQE _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(YaUv _ _ _(proj1 Me)_ _ Caller).
* unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 s after ev rec _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))_).
intros q0([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End QcJz.

Module QcJA.
Import Qcs Qdj.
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
Import QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW QE0 Q8y Qgg Qbg QFC QBe QaW Qag QmP QkW Qbl.
Import Qcka QcJu Qtj Qpa QdZ.
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Import QnJ QcJz Qb39 QaSB Qcf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yelf(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall(a z last:S)ev rec ca sender sp m v,
reached Yz s YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return v),last) /\
mapped z /\YG ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ybd z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\Ya z(strlit "child_mark")sp /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\
Yj z m 16=panSem.Word sender /\Yj z m 32=panSem.Word ca /\
Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ycv bs tx msg fence first z sender /\Yb4 z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\Yaw a ev rec /\Yaw z ev rec /\
Yn5 a ev rec /\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaK a ev rec tail /\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yj z m 152=Yj z ev 168 ->Yj z m 160=Yj z ev 176 ->
(exists e c,Ya0 last e c) ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last.

Theorem Yiht head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->
(exists e c,Ya0 t e c) ->
Yelf head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yels head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold Yels.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(YbW6 a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(YafB a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YaNj en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(Ybl0 input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(Ycog input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(YewL head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ybfm a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(Yf4C a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(YaAu en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z y E Rz). }
apply(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key Yfw ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yj;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yj;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];[|congruence].
destruct Post as(e & c & S0).
exists e,c;exact(YpM t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[Yfw List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgF a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yiz a en bs tx msg fence first owns R(YbN _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QcJA.

Module Qc22.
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
Import QY QT QU QcW QZ QbF Qap QQ QiP QgB QoL Qmh QiX Qj4 QN Qad Qaw.
Import Qdd QxG Qko Qj7 QyW.
Import QJ QAX QsB QaRX QbA QcK QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma Yihq input ctxt s0 k(s opened entry:S)m ev child cr aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->
mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->
Yj s m 152=panSem.Word aa ->Yj s m 160=panSem.Word ak ->
w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
YG child ->w2n cr+104<=w2n child ->
(forall a,~YHY cr a ->memory entry a=memory opened a) ->
Yj entry child 168=panSem.Word aa /\Yj entry child 176=panSem.Word ak.
Proof.
intros D Site M(hp & fp & sp & (Hp & Fp & Sp) & Ord)Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:YaL s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(YFz s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybo s m 120)Open)as CodeRoom.
assert(LA:Y8(memory s)m 152=aa)by(unfold Y8;unfold Yj in AA;rewrite AA;reflexivity).
assert(LK:Y8(memory s)m 160=ak)by(unfold Y8;unfold Yj in AK;rewrite AK;reflexivity).
destruct(YbKK input ctxt s0 k s opened m(n2w 2) (ValWord child)hp fp m D Site Kind Msg P Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c & [= <-] & _ & (CA & CK) & _ & _).
assert(Above:forall i,i=168 \/i=176 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j & J & Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !Ybo,CA,CK,LA,LK;auto.
Qed.
End Qc22.

Module Qc23.
Import Qcs Qdj.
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
Import QIQ QhC QS8 Qaht QazL QE0 QbO2 QbO1 QMx QbO0 QeD Qb9 Qvg QbYo Qas QY QT Qdd Qcr Qc5 Qj7 Qan QZ Qap QaE Qaj QaD QbK QQ QbZ Qab Qai QC6 Qaf QJ Qac Qaa QN QdY QG.
Import QcJk QcJq QcJr QcJs Qtj Qpa Qa8B QdZ Q1H.
Import Qazm QbPf Qc2W Qc2V.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).

Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma YifZ head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YD entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YG child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
YdS(w2n cr)(globals entry) ->YgE entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Yb4 entry bs tx msg fence first recipient ->
YD origin parent ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->
YI3 entry bs tx msg ->Ybh8 pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgAz pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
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
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(Yffk head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgF entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(YgAs pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Low
(Yc1a pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Init Reads))Body Flow Cut _).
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
2:exact(proj2(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qc23.

Module Qdzj.
Import Qcs Qdj.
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
Import QIQ QbTo Qb3M QSu QbYF QaDC QSv Qa09 QazL Qf3 Q1H QvN QyV QaRb Qb9 Qamx QbpI QDP Qah QiP QcO Qac Qad Qaw.
Import QhC QaVn QbwO QbKu QbGZ QbDw QSX Qa8s QbwW Qaht QE0 Q5W QeD Qvg Q8y Qas QY Qgg QT QU Qb8 Qan QaK QZ QbF Qap Qbg Qcc QFC QaD QQ Qa6 QbS Qab Qai QBe QJ QaW Qag Qaa QmP QN QkW QdY QG Qaz Qbl.
Import Qaj QV3 Qtj Qa8B QcJt QdZ Qni QbM.
Import QcJA Qc22 Qb39 Qc23 QcJo QbPf QaRX QakG Qpa QbDp QdL QaE QsB QcK QbA QbK.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YigX head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached QG.entry_call boot main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->w2n YF<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yce s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 boot pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA boot))YaD ->YZz boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yelf head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent & pr & _ & _ & _ & E0 & _)L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaN _ _ _ _ Dispatch))as Time.
unfold Yelf.
intros a z last ev rec ca sender sp m v(Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqZ ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QV3.Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YmK s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ya1y s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al
(conj(N.le_refl _)Lim) (eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yao key YagP _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);
destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yao(Yae true)YagP _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YexG z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa & ak & Linked).
destruct(Ygjh z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0 & BK0).
destruct(Yihq input ctxt s0 k op opened entry m ev child cr(Y8(memory z)ev 168) (Y8(memory z)ev 176)D
(Yn _ _ _ _ _ _ Site Path)Mop ltac:(change(Y7(Yl op));now rewrite E)
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Ptr)Bound Msg Tag
ltac:(unfold Yj;rewrite Me;exact(eq_trans AA(Ybo z ev 168)))
ltac:(unfold Yj;rewrite Me;exact(eq_trans AK(Ybo z ev 176)))
BA0 BK0 Open Fc Gap Other)as(AddrA & AddrK).
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(Ybh9 input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)
as(Ef & Cf & _ & KeepF).
assert(Reads:Yqj z entry bs tx msg).
{ destruct(proj1 Tbl)as(p & old0 & fresh0 & warm0 & Lay).
pose proof(proj1 Lay)as Ptr0;unfold Yo in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as <-.
refine(Yb2p z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay(Hp hp H)
(N.le_refl _) (eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_).
intros q I;apply Lower;pose proof(Ysq z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(YifZ z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0(proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(L:forall i,i=168 \/i=176 ->Yj last child i=Yj entry child i).
{ intros i I;destruct(Yexd child cr i Fc Gap I)as(Away & Hi).
unfold Yj;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(YgAD z last bs pl rows n bo arr tx log builder msg fence first ev child cr _
(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked))_ _ Fc Bottom Gap
(eq_trans(L 168(or_introl eq_refl))AddrA)(eq_trans(L 176(or_intror eq_refl))AddrK)Post).
- refine(Yc09 z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+ rewrite Dl,Df,(YbN _ _ _ _ At);exact(YbN _ _ _ _ Reach).
+ rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold YD;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qdzj.

Module Qdzk.
Import Qlj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaKh Qb36 Qcj0 QhR Qc2w QcI7 Qcbm Qbul QaGf Qpx Qvg QdA QT Qau QR6 Qan Qa1 Qbj Qc6 QaD QbE Qa5 QQ QaQ Qai QaH QJ Qlg Qaa QN QG Qay Qaz QdZ Qaw.
Import Qas QnJ QbG5 Qc2x.
Import Qab Qc2y Qc2K Qa6 Qdi.
Import Qc2S Qr2.
Import QaDT QiF Qqx Qa8B Q8y Qdy0 QauF Q4v Qpb Qkv Qa8r Qcc Qad Qac QaK Qcy Qca.
Import Qpa Qdy7 QaIM Q1H QaSB Qtj.
Import Qdzj QcJA QcJz QcJy QcO.
Import QTj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).


Lemma Yjpl input ctxt s0 k lower sys cut x y kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Yah bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->YZz start pl ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq7 head cut ->
QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
YuN start y bs tx msg fence first ->YbL start y ->
evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->
YbRi YaiB(dec_clock x)y j ->
(YbM(dec_clock x)y j ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y) ->
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(Ycf head x Pr))as Ma.
destruct(Yfcp(dec_clock x)y j Ma Run W Case)as[Finish|(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End)].
{ exact(Rest Finish). }
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:Yut start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YF<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(Y56 msg tx x en eq_refl(proj1(proj2 G))) (YmY bs tx msg fence first x en eq_refl Ready)
L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(Yih5 head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjS input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(Yiht head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjS input ctxt s0 k sys _ head D Sys Path)SP Bo
(ex_intro _ ev(ex_intro _ rec(YpM y u ev rec(eq_sym End)St)))_).
refine(YigX head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib(YjS input ctxt s0 k sys _ head D Sys Path)Input Pl Bo).
destruct J as(_ & (c & r & a & d & Fr & Lo & Gap & Stack & _) & _).
exists c,r;auto. }
2:{
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
exact(Yj2W cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B
(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y56 msg tx x en eq_refl(proj1(proj2 G))) (YmY bs tx msg fence first x en eq_refl Ready)
(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)
SP eq_refl PL O BA Low Nib Input Pl Bo
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(YpM y u ev rec(eq_sym End)St)))). }
destruct Bank as(ev & rec & tail & root & stack & ((E & R & _) & _) & Nest & Spill & _).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns & (hp & _ & _ & _ & Ptr & Al & Cap & _) & _).
assert(Hp:Yo u hp)by(change(Yo(Yl u)hp);rewrite <-End;exact Ptr).
exact(YkmY(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B
(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)
(Y56 msg tx x en eq_refl(proj1(proj2 G))) (YmY bs tx msg fence first x en eq_refl Ready)
(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP
(ex_intro _ hp(conj Hp(conj Al Cap)))PL Input).
Qed.
End Switch.
End Qdzk.

Module Qckg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ QaGf Qax2 Q4v Qgw Qia QoU QZ Qf7 Qcc QaE QbS Qbp Qt3 Qcf QeX QN Qbh Qjp Qad QnQ.
Import QbgB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import QbYy QabQ Qa5K QbeO Qpa QdA QQ QY Qap Qae Qb8 QcO QTj Qkv QeJ Qba6 QaMW Qac Qfq Qh8.

Import Qbir Qa9P QOF Qa4s Qpf.
Definition Yc6d(s t:S):Prop:=
forall child rec p r tail,YaK s child rec((p,r)::tail) ->
Ya0 t p r /\ YtW t p r /\Ycp t p r /\YxP t tail /\
exists l,YBC t p r l /\Yj t p 88=panSem.Word l.

Lemma YkNi(start s en z t:S)child top ev rec tail bs tx msg fence first hp:
YuN start s bs tx msg fence first ->
Yc6d s t ->
YaK s child top((ev,rec)::tail) ->YjD s en ->
Yek bs tx msg fence first s ->Yq6 s ->Yo s hp ->
w2n msg+176<=scratchStart ->mapped z ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
YHj en z ev rec bs tx msg fence first ->
(return_view z ev rec ->Ybj8 s z ev hp) ->YtC t ev rec tail.
Proof.
intros(((c & r & frames & root & stack & Live & Nest & Ch & _) & X) & CR)
Next Current(High & _)Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New & Ex & Full & Tail & l & Place & Slot).
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold YD in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(Ylb s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old & _ & (_ & Tl & _) & _) & _).
pose proof(YeP1 s c r _ bs tx msg fence first hp Current Read(CR c r _ Current)Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(YaJ _ _ _ NP)as((Fr & Gap & _) & _).
pose proof(proj1 Frc)as Bottom.
assert(St:Yce t).
{ exists ev,rec;refine(conj Fr(conj _(conj Gap New)));lia. }
destruct(Ybyv en z t ev rec bs tx msg fence first Low M St End Exit)as((_ & Obs & _) & _).
assert(Post:forall a,Yax5 ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
- now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya0 u ev rec)by(change(Ya0(Yl u)ev rec);now rewrite <-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YboP h u ev rec Mh Fr Gap L Run))a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(YdIZ t ev rec tail _ Full Tail).
refine(Ygu4 s t ev rec tail hp(proj1(proj1(Old c r _ Current)))_ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(Ylf _ _ _ _ _ NP p q I)as(Above & Fp).
refine(YZX s t ev p q _ Fp Above(Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n Yy)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(Yc0P z t ev rec Fr Full(fun a W=>Post a(or_introl W)))b len Alloc).
Qed.
End Qckg.

Module QbKx.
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
Import Qd6 Q8i Qgb QY QT QZ Qap QaE QaV Qa0 QQ QdS QdX Qcf QJ QxF Qjt QN Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qpf.

Definition YU6(s t:S)ev:Prop:=
(forall i,i=8 \/ i=88 \/ i=232 ->Yj t ev i=Yj s ev i) /\
exists sp cap,Yj t ev 16=panSem.Word sp /\Yj t ev 232=panSem.Word cap /\w2n sp<=w2n cap.

Lemma push_slots(s t:S)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->Yh3 s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
(exists rv,r=Some(panSem.Return rv)) /\globals t=globals s /\YU6 s t ev.
Proof.
intros M Fr Ev(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)Fit Width Run Flow.
unfold Yh3,Ybh in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(Full & _);lia. }
destruct(YczK s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G & _).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold Yj;apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
+ unfold Ylg;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(YgYl s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)
as(b & h & c & _ & _ & _ & H & C & L & _).
exists h,c;auto.
Qed.

Lemma YcOz(s t:S)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
Yh3 s ev ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
r=None /\globals t=globals s /\YU6 s t ev.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv & Bad) & _);discriminate Bad.
Qed.
End QbKx.

Module QbeQ.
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
Import panSem.
Import lemmas.
Import SourceSemantics Parameters.
Import asm.
Import alignment.
Import ffi.
Import Qpf QOF QY Qgw Qia QWo QZ Qcc QaE QQ QbS Qxg Qt3 Qai Q96 QOf Qcf QN QG Qbh QyZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma YgU3 {F}(start s y:state 64 F)lower ev rec parent prev rest:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock s ->clock y<=clock s ->
Yt4 start s ->YaK s ev rec((parent,prev)::rest) ->
YdV s y parent prev ->
Ya0 y parent prev ->YtW y parent prev ->
YtC y parent prev rest ->
(exists l,YBC y parent prev l /\Yj y parent 88=panSem.Word l) ->
Yt4 start y.
Proof.
intros M Base U0 P0 Low Clk((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & L & PB) & X)
Chain Obs St Ex Packet(l & Place & Slot).
assert(U:YC QG.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:YB QG.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act & Cur & _).
destruct(X ev rec _ Chain)as((old & _ & (_ & Tl & _) & _) & _ & _ & Parked).
destruct Chain as(E & R & Chain).
unfold YD in E,Ec;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_ & V & _);unfold Yj in *;congruence. }
subst p1.
destruct(YaJ _ _ _ NP)as((FrP & GapP & _) & _).
assert(Obs16:forall i,List.In i[16;48;56] ->Yj y prev i=Yj s prev i).
{ intros i I;unfold Yj;apply Obs;apply(Y2L parent prev prev i GapP(or_introl eq_refl));
[destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfVr start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YTB start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY & LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite Yq in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YaP2 s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_ & Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail(Q & V & Ch).
unfold YD in Q,Act;rewrite Act in Q;injection Q as <-;rewrite Cur in V;injection V as <-.
pose proof(Ylb _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(YbvQ s y root stack0 parent prev rest NP(fun p b I=>Tl p b(or_intror I))Parked High).
Qed.
End QbeQ.

Module Qdzl.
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

Import Qpf QOF QbpP QbaZ Qr2 Qtj Qpa QbeQ QabQ QTz QdA QY Qh8 Qcz QZ Qdi Qa1 Qbj Qcc QaD Qa5 QQ Qxg Qt3 Qai QcO Qcf Qac QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbKx Qada Q8i QcW QRN Qah QPg Qp2 QbF QaE Qap Qbh QeJ QbA.

Lemma YkMf(start x en z:S)child rec parent prev kind message rest rv bs pl rows n bo arr tx log buf msg fence first:
Yt4 start x ->Yq9 x en child rec parent prev kind message rest ->
YjD x en ->
YBl bs pl rows n bo arr tx log buf msg fence first en ->
YkO en parent prev ->
mapped en ->evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) ->
YD z parent ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
w2n(Y8(memory x)rec 48)<=w2n prev ->YU6 en z parent ->
Ya0 z parent prev /\YtW z parent prev /\
exists l,YBC z parent prev l /\Yj z parent 88=panSem.Word l.
Proof.
intros(_ & All) (Chain & Link & NZ & Fc & Lo & Gap & Above & Fr & Room & Act & Cur & EnLink)
(High & Keys & _) (_ & e & q & p & r & tag & m & (Ev & R & (ew & Empty) & _) & L & _ &
(base & old & cap & B & _ & C & _ & Limit & Bottom & End) & _)
(_ & Apart)M Run A Rc Mark(Keep & sp & cap' & H & Cp & Size).
unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-;rewrite Cur in R;injection R as <-.
destruct L as(Eq & _);rewrite(proj1 EnLink)in Eq;injection Eq as <-.
rewrite Keep,C in Cp by auto;injection Cp as <-.
destruct(All child rec _ Chain)as((l0 & ((_ & _ & a & b & E & D & _ & _ & _ & Tag) & _) ) & (l & Place & Slot) & _).
unfold YD in E;rewrite(proj1 Chain)in E;injection E as <-;rewrite(proj1(proj2 Chain))in D;injection D as <-.
destruct Tag as[Bad|Valid];[rewrite(proj1(proj2(proj2 Link)))in Bad;injection Bad as Eq;contradiction|].
destruct(Yg02 _ _ Valid)as(_ & _ & Low & Ordered & _).
destruct(YcQm en z rec rv(proj1 M)Cur Run)as(Fp & Top).
assert(Word:forall i,i<=56 ->Y8(memory en)rec i=Y8(memory x)rec i).
{ intros i Sm;unfold Y8;rewrite High;[reflexivity|].
change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt child);lia);lia. }
rewrite Word in Fp,Top by lia.
assert(Bz:Yj z parent 8=panSem.Word base)by(rewrite Keep by auto;exact B).
assert(Cz:Yj z parent 232=panSem.Word cap)by(rewrite Keep by auto;exact C).
split.
- split;[exact A|split;[exact Rc|split]].
+ exists ew;rewrite(Yao _ _ empty_key_call_graph(Qcz.finish_body,en)(proj1 M)eq_refl _ _ Run);exact Empty.
+ exists base,sp,cap,(Y8(memory x)rec 56),(Y8(memory x)rec 48).
refine(conj Bz(conj H(conj Cz(conj Size(conj Limit(conj Bottom(conj End(conj Top(conj Fp(conj Low(conj Ordered _)))))))))));lia.
- split.
+ exists base,cap,(Y8(memory x)rec 48);exact(conj Bz(conj Cz(conj Top(conj Mark(Apart base cap B C))))).
+ assert(Q:forall i,i=8 \/ i=88 \/ i=232 ->Yj z parent i=Yj x parent i).
{ intros i I;rewrite Keep by exact I;unfold Yj;apply High;change(w2n Yy)with scratchStart.
pose proof(proj1 Fr);pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in *.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split;[intros b c;rewrite !Q by auto;apply Place|rewrite Q by auto;exact Slot].
Qed.
End Qdzl.

Module Qa1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QDE QabQ QTz Qcz QZ Qf7 QaE QQ QbS Qbp Qxg QjA QqG QN Qaq Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition YaJb(s t:S)p:Prop:=
forall b len,Yef s p b len ->forall a,YA b len a ->memory t a=memory s a.

Lemma YkOX(start x en z:S)child rec parent prev rest kind message bs tx msg fence first rv:
Yt4 start x ->
Yq9 x en child rec parent prev kind message rest ->
mapped en ->evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) ->
YHj en z parent prev bs tx msg fence first ->
YxP en((parent,prev)::rest) ->
(forall p r,List.In(p,r)rest ->YaJb en z p) ->
YxP z rest.
Proof.
intros((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & _) ((E & R & Chain) & _)M Run Exit Packets Keep.
unfold YD in Ec,E;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
pose proof(Packets parent prev(or_introl eq_refl))as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(YccC en z root stack0 parent prev rest hp NP(fun p r I=>Packets p r(or_intror I))H
(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YWE Qcz.finish_body en z low _(proj1 M)_ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros a Above;apply(proj1(proj2(proj2 Exit))).
split;[now right|];intro Eq;subst a.
destruct(YaJ _ _ _ NP)as((_ & Gap & _) & _).
rewrite Yq in Above by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qa1b.

Module Qc24.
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

Import Qpf QOF QbpP QbaZ Qr2 Qtj Qada Qpa Qckg QbKx Qdzl Q8i QTz QdA QY Qh8 Qcz QiR Qoc Qdi Qa1 Qbj Qf7 Qcc QaD Qa5 QQ Qcf QJ Qac QbA QTj QN Qbh.
Import QaGf QbgB.
Import Qa1b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yj6T(x y:S)j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YuN start x bs tx msg fence first ->
Yq6 x ->

Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
YkO en p r /\YBl bs pl rows n bo arr tx log buf msg fence first en /\
(exists rv,result=panSem.Return rv) /\YU6 en z p /\Ycp z p r /\
YxP en((p,r)::tail) /\(forall q pr,List.In(q,pr)tail ->YaJb en z q)) ->Yc6d x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Ord Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
2:{ destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(_ & _ & (rv & Bad) & _);discriminate Bad. }
pose proof(Credit mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit & _).
destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Room & Entry & _ & Slots & PacketZ & AllEn & Keep).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1 & R1 & Sp).
pose proof Current as(C2 & R2 & Sp2).
rewrite C1 in C2;injection C2 as <-;rewrite R1 in R2;injection R2 as <-.
pose proof(Ylb _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as <- <- <-.
assert(Older:YxP y tail).
{ change(YxP(Yl y)tail);rewrite End,Back.
exact(YkOX start x en z child rec p r tail kind m bs tx msg fence first rv
(proj1 Full)Parent Me Call Exit AllEn Keep). }
assert(Packet:Ycp y p r).
{ change(Ycp(Yl y)p r);rewrite End,Back;exact PacketZ. }
pose proof(Yg0O x rec p r kind m
(proj2(Ord child rec _ Current)child rec(or_introl eq_refl))
(proj1(proj2 Parent))(proj1(proj2(proj2 Parent))))as Mark.
pose proof(YkMf start x en z child rec p r kind m tail rv bs pl rows n bo arr tx log buf msg fence first
(proj1 Full)Parent Protection Entry Room Me Call(proj1 Exit) (proj1(proj2 Exit))Mark Slots)as Shape.
assert(Post:Ya0 y p r /\YtW y p r /\exists l,YBC y p r l /\Yj y p 88=panSem.Word l).
{ change(Ya0(Yl y)p r /\YtW(Yl y)p r /\
exists l,YBC(Yl y)p r l /\Yj(Yl y)p 88=panSem.Word l).
rewrite End,Back;exact Shape. }
destruct Post as(St & Ex & L).
exact(conj St(conj Ex(conj Packet(conj Older L)))).
Qed.
End Cleanup.
End Qc24.

Module Qb4a.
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
Import QblB Qb3x Q9E Qbpz Qas Qa2 QU Qm5 QzN Qp7 QatP QoU Qap Qf7 Qm4 QaD Qj8 QQd QdL QQ QTV QbW QeX Qbf QN Qaq Qar QaxV.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma YcnI {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->Yat(YcJ x parent)r) ->
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya6 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Theorem Yheb {F}(x s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo p:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
Ycn s bs tx msg fence first[(parent,previous)] ->Ycp s parent previous ->
YHP s parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 s parent fence ->
w2n log+YH<=w2n tx ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
evaluate(Yc0,s)=(None,t) ->
packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Current Older E.
destruct(YJ1 s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Current)
as(L0 & R0 & A0).
destruct(YJ1 x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Older)
as(L1 & R1 & A1).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 L1 R0 R1)
as(L & Rows & Sub).
assert(RowAway:forall r,List.In r L ->Yat(YcJ s parent)r)
by(intros r I;exact(A0 r(proj1(Sub r I)))).
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(hp & old & fresh & warm & Lay & _).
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
intros base0 k Alloc;pose proof(Away base0 k b len Alloc Seg)as Clear;unfold YS in Clear;lia. }
refine(YcnI x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r I;exact(A1 r(proj2(Sub r I))). }
refine(Yd0y s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros a[[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
* apply Early;unfold YA in B;lia.
* apply Early;unfold YA in T;lia.
* apply LK;right;right;now left.
* apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(Ycu s hp _ _ _ _ Rep Base Wide b len S)))).
* apply Early;unfold YA in J;lia.
Qed.
End Qb4a.

Module QbKy.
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
Import QcHf Qakg Qb4a QCE Qvg Qa5v Qas QgW Qcj QFK QT QU QsA Qp7 QatP Qap QaD QQ Qqk Qac QN Qad Qbo.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Section Storage.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Local Abbreviation frozen:=(fun x s:state 64 F=>fun p=>packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).

Lemma Yf15(x s t:state 64 F)p hp top:
table_heap_frame s t hp top ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
frozen x s p ->frozen x t p.
Proof.
intros Frame Keys Live.
destruct(YJ1 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & Rows & Sep).
exact(YcnI x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(Yv0 s t hp top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Rows Frame Keys Before After)Sep).
Qed.

Lemma frozen_frame(x s t:state 64 F)p:
Yl t=Yl s ->frozen x s p ->frozen x t p.
Proof.
intros Frame Live.
destruct(YJ1 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & Rows & Sep).
exact(YcnI x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(YcK s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Before After Frame Rows)Sep).
Qed.

Lemma YkTo(x s t:state 64 F)child bound account storage p:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->
frozen x s p ->frozen x t p.
Proof.
intros M Ch Fr Access Links Call Live.
destruct(YJ1 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & R0 & Sep).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

pose proof(Yh5 s en bound child account storage eq_refl Access)as Ra.
assert(R1:Ybs en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L)
by exact(YcK s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
refine(YcnI x(set_locals(locals s)last)p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ Sep).
refine(YcK last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(Yd60 en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body).
Qed.

Lemma YbrW(x s t:state 64 F)p:
memaddrs t=memaddrs s ->be t=be s ->
(forall key,List.In key storage_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
frozen x s p ->frozen x t p.
Proof.
intros D B G W Live.
pose proof Live as(_ & (_ & _ & _ & _ & _ & _ & (h & _ & _ & _ & H & A & Cap & _) & _) & _).
refine(Yf15 x s t p h h _ _ Live).
- constructor;[exact H|unfold Yo;rewrite G by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply G;cbn;tauto|apply G;cbn;tauto|exact D|exact B|].
intros;apply W;change(w2n h<=scratchStart)in Cap;lia.
- intros k I;apply G;cbn in I|-*;tauto.
Qed.
End Storage.
End QbKy.

Module Qcvb.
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
Import Qd6 Qgb QY QT Qyl QT7 QBk QuS Qap QahF QjE QoK QaE Qm4 QaV Qa0 QQ QUq QYE QwA Q8F QdX Qqk QR5 QwM Qcf QJ Qamb Qjt QN QRe Qae.
Import Qbw7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qam0 Qcbp QbKy Q8i QadU Qa5v Qas QY Qyl Qa2 Q6d QBk QuS QatP QZ Qap QaE Qm4 QaD Qbr QQ QwA Qqk Qcf QN QBl Qai0 QRe.
Import QbKx QxF Qbh Qac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yalr(s u t:S)ev:
(forall i,i=8 \/ i=88 \/ i=232 ->Yj u ev i=Yj s ev i) ->
YU6 u t ev ->YU6 s t ev.
Proof. intros Keep(H & Z);split;[intros i I;rewrite H,Keep by exact I;reflexivity|exact Z]. Qed.

Lemma YgVo {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros i I;unfold Yj;set(a:=(ev+n2w i)%w).
assert(Above:w2n ev<=w2n a)by(unfold a;rewrite frame_offset by(first[exact Fr|lia]);lia).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;unfold a in Eq;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem Ygpf(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yh3 s ev ->r=None /\YU6 s t ev.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)E Flow)as(u & SetData & Push).
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu & Vu).
pose proof(YP _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YgVo s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yh3 u ev)by(unfold Yh3,Ybh in *;rewrite !Keep by auto;exact Fit).
assert(Paid:r=None /\globals t=globals u /\YU6 u t ev).
{ destruct Q as[->| ->].
- exact(YcOz u t[YWd 0]ev rec r Mu Fr(proj1 Iu)Fu Push Flow).
- exact(YcOz u t[YWd 1]ev rec r Mu Fr(proj1 Iu)Fu Push Flow). }
split;[exact(proj1 Paid)|exact(Yalr s u t ev(fun i J=>Keep i ltac:(tauto))(proj2(proj2 Paid)))].
Qed.

Theorem creation_result_slots(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in

mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
r=None /\YU6 s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
destruct(YcOz x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Push Flow)as(E & _ & Z).
split;[exact E|].
change(YU6 s(Yl t)ev);rewrite End.
refine(Yalr s x z ev _ Z).
intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia.
Qed.
End Qcvb.

Module Qcvc.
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
Import QaKh Q1H Qtj QaXU Qpa Qbnx QbTA QbKx Qcvb Q8i Q9E QbM Qas Qcj QY QU QBk QuS Qm5 QcW QZ Qap Qf7 Qcc QaE QbQ Qm4 QaD Qpb QQd QQ QKc QOg QwA Qqk Qams QaH QTV Qac Qni QeX QN QdO Qay Qet QV2.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YfXb(s u v:S)child parent previous o:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\YU6 s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_ & Ja & Ia & _ & High & _).

destruct(Ygpf c v Yy8 parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR & Done).
split;[exact NoneR|refine(Yalr s c v parent _ Done)].
pose proof(YP _ _ _ _ Roll Mu)as Ma.
pose proof(YKC a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros j J;unfold Yj;rewrite Keep.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yfb3(u c:S)child parent previous:
let builder:=BuilderKeyBuffer buf in
YG parent ->mapped u ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->

Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,c) ->
forall i,i=8 \/ i=88 \/ i=232 ->Yj c parent i=Yj u parent i.
Proof.
intros builder Fr Mu Above Ch Iu Cu Pu Logs Fu Succ.
assert(Site:Qams.Ycup u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(Yb7f u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
destruct(Yc0x u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top & _ & _ & _ & Fields & _).
pose proof(proj1 L)as(H & Al & Max & _).
destruct(Yc6j u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ)as(_ & l & Sl & Sc & _).
intros i[->|[->| ->]];[apply Fields;cbn;tauto|congruence|apply Fields;cbn;tauto].
Qed.
Theorem accounting_slots(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\YU6 s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YfXb s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

destruct(Ygpf c v YtA parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR & Done).
split;[exact NoneR|refine(Yalr s c v parent _ Done)].
intros i I;rewrite(Yfb3 u c child parent previous Fr Mu Above Ch Iu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ i I).
unfold Yj;now rewrite Mem.
Qed.
End Return.
End Qcvc.

Module Qdzm.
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
Import QDE Qa2 QuS QZ Qap QbV Qf7 QacI Qbw QaE QQ Q06 QJ QN QQ9 Qad QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yiam(x s t:S) (ev rec:word 64)r:
mapped x ->YG ev ->YD s ev ->
w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->evaluate(YiF,s)=(r,t) ->Ycp x ev rec ->Ycp t ev rec.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YP _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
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
assert(HK1:FLOOKUP(globals s)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr")).
{ exact(YbD _ _(Ybw(strlit "heap_ptr")8)YrJ
ltac:(vm_compute;reflexivity)x s _(proj1 Mx)Copy). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbD _ _(Ybw(strlit "heap_ptr")8)YiF
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(YmX x t ev rec Gi(eq_trans Dom Dx)_ _).
- intros low(h & Ph & B);exists h;split;[unfold Yo;rewrite HK2,HK1;exact Ph|exact B].
- pose proof Gi as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros a A;rewrite HK.
+ apply K;destruct(Ydgu x ev rec hp a(Yev _ _ _ Gi)Fe H A);lia.
+ destruct(YaI9 x ev rec hp a(Yev _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qdzm.

Module Qckh.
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
Import Qb9 QoU QaR QN Qaq.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YcZu(s:S)parent bs tx msg fence first q:Prop:=
exists owns b len,YZ s bs tx msg fence first owns /\
owns b len /\w2n msg+176<=w2n b /\YA b len q /\
forall d k,YcJ s parent d k ->w2n b+len<=w2n d.

Definition Ybtt(s t:S)parent bs tx msg fence first:Prop:=
forall q,YcZu s parent bs tx msg fence first q ->memory t q=memory s q.

Lemma YdIs(s:S)parent bs tx msg fence first q:
YcZu s parent bs tx msg fence first q ->w2n q+8<=scratchStart.
Proof.
intros(owns & b & len & (h & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
& Held & _ & (Lo & Hi) & _).
destruct(Bounds b len Held)as(_ & _ & Limit);change(w2n h<=scratchStart)in Max;lia.
Qed.

Lemma YjQF(s u t:S)parent bs tx msg fence first:
Yb1 s u bs tx msg fence first ->
(forall b len,YcJ u parent b len ->YcJ s parent b len) ->
Ybtt s u parent bs tx msg fence first ->Ybtt u t parent bs tx msg fence first ->
Ybtt s t parent bs tx msg fence first.
Proof.
intros Pass Back First Second q Old.
rewrite <-(First q Old);apply Second.
destruct Old as(owns & b & len & R & Held & High & Cell & Gap).
exists owns,b,len;split;[exact(Pass owns R)|split;[exact Held|split;[exact High|split;[exact Cell|]]]].
intros d k A;exact(Gap d k(Back d k A)).
Qed.
End Qckh.

Module Qc25.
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
Import QuS QZ Qap QbV Qbw QaE QQ QJ QN QQ9 QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgRY(s t:S)ev r:
mapped s ->YG ev ->YD s ev ->
evaluate(YiF,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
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
intros;apply HK;lia.
Qed.

Lemma Yian(x s t:S) (ev rec:word 64)r:
mapped x ->YG ev ->YD s ev ->
w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->evaluate(YiF,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory x a.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YP _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
intros a Low;rewrite(YgRY s t ev r M Fe Ev Run a Low);apply K;now left.
Qed.
End Qc25.

Module Qc26.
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
Import QbKx QY Qyl Qah QU Qce Qcz Qow QuS Qm5 QZ Qap QbV Qbw QaE QJ8 QQ QwA Qqk QJ QN QyE QQ9 QbU QcE.
Import Qf7 Qdzm.
Import Qckh Qc25.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma slots_after(base0 x t:S)ev:
YU6 base0 x ev ->
(forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->Yj t ev i=Yj x ev i) ->
YU6 base0 t ev.
Proof.
intros(K & h & c & H & C & L)Keep;split.
- intros i I;rewrite Keep by tauto;apply K;exact I.
- exists h,c;rewrite !Keep by auto;auto.
Qed.

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yiap(base0 x s t:S) (ev rec:word 64)r:
mapped x ->YG ev ->YD s ev ->
w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->evaluate(YiF,s)=(r,t) ->YU6 base0 x ev ->YU6 base0 t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YP _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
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
refine(slots_after base0 x t ev Gi _).
intros i I;unfold Yj;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.

Lemma YjGw(en s last:S)result parent prev kind bs tx msg fence first:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcz.finish_body en YdO s ->
YG parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(forall p v,(p=Yji \/p=YkE) ->
evaluate(p,s)=(None,v) ->Ywl v scratchStart(w2n prev)) ->
(forall p v o,(p=Yji \/p=YkE) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\YU6 en v parent /\Ycp v parent prev /\Ybtt en v parent bs tx msg fence first) ->
(exists rv,result=panSem.Return rv) /\YU6 en last parent /\Ycp last parent prev /\Ybtt en last parent bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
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
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=Yji \/p=YkE) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yji;now split;[left|].
- exists YkE;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p & Which & Arm).
pose proof(proj1(Account p u _ Which Arm Flow))as Bad;discriminate Bad.
- destruct(Transfer u None Pick(or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }

destruct(Account p u None Which Arm(or_introl eq_refl))as(_ & Slots & Packet & Keep).
split;[now exists rv|split].
2:{ split.
2:{ intros q Old;rewrite(Yian u t last parent prev _(YP _ _ _ _ Pick M)
Fr Ev Gap(Range p u Which Arm)Run Release(q:word 64) (YdIs en parent bs tx msg fence first q Old)).
exact(Keep q Old). }
exact(Yiam u t last parent prev _(YP _ _ _ _ Pick M)
Fr Ev Gap(Range p u Which Arm)Run Release Packet). }
exact(Yiap en u t last parent prev _(YP _ _ _ _ Pick M)
Fr Ev Gap(Range p u Which Arm)Run Release Slots).
Qed.
End Qc26.

Module QaTh.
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
Import QDE Qd6 Qpf QOF QbKx QY QT QZ Qap Qf7 QaE Qa0 QQ QdS QdX Qt3 Q06 Qcf QJ QxF Qjt QN Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YER(s:S)ev rec:=exists l,Yj s ev 88=panSem.Word l /\YBC s ev rec l.

Lemma push_full(s t:S)ev rec rv:
mapped s ->YG ev ->YD s ev ->Yge s ev ->Yh3 s ev ->
YER s ev rec ->Ycp s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->Ycp t ev rec.
Proof.
intros M Fr Ev(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)Fit
(l & Slot & Place)Full Width Run.
unfold Yh3,Ybh in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(YczK s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G & _).
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
pose proof(Yev s ev rec Full)as Pair.
refine(YmX s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low;rewrite G;auto.
- intros a Own.
apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia)Width Run).
+ assert(Apart:(forall q,Yj s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as <-;exact Bound. }
destruct(YP4 s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold Ylg;lia.
+ destruct(Ydgu s ev rec hp a Pair Fr H Own)as[Below|(_ & Away)];[|apply Away;cbn;auto].
intro Eq;subst a;destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Pf.
rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YeoS(s t:S)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
Yh3 s ev ->YER s ev rec ->Ycp s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Ycp t ev rec.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Bank Place Full Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(push_full en z ev rec _ M Fr Ev Stack Bank Place Full Width Body)as Post.
refine(YmX z _ ev rec Post eq_refl _ _);intros;assumption || reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv & Bad) & _);discriminate Bad.
Qed.
End QaTh.

Module Qa5L.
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
Import QDE Qam0 Qcvb QaTh Q8i QadU Qas QL4 QY Qyl QT7 QBk QuS QZ Qap QahF Qf7 QacI QaE Qm4 QQ QUq QYE QwA Qqk QqM QR5 Qcf Qac QxF Qamb QN Qbh Qai0 Qad QRe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YarV(s t:S)ev rec:
(forall i,i=8 \/ i=88 \/ i=232 ->Yj t ev i=Yj s ev i) ->
YER s ev rec ->YER t ev rec.
Proof.
intros Keep(l & Slot & Pl);exists l;split;[rewrite Keep by auto;exact Slot|].
intros base cap;rewrite !Keep by auto;apply Pl.
Qed.

Lemma YfL1(s:S)ev rec hp a:
Ycp s ev rec ->YG ev ->Yo s hp ->YdW s ev a ->
forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w.
Proof.
intros F Fr Hp A j J Eq;subst a.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct(YaI9 s ev rec hp _(Yev _ _ _ F)Fr Hp A)as[E|[E|E]];
try apply(f_equal w2n)in E;cbn in J;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YkMR(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(Yn7,s)=(None,t) ->
Ycp s ev rec ->Ycp t ev rec.
Proof.
intros M Fr Ix Zero Run.
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intro Full.
refine(YmX s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low(h & Ph & B);unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
exists top;split;[exact Hst|lia].
- intros a Own.
pose proof(YfL1 s ev rec hp a Full Fr Ptr Own)as Sep.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
+ destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
+ pose proof(YQ0 s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(YacS s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[|exact Sep].
destruct(YxU s ev rec hp a(Yev _ _ _ Full)Fr Ptr Own)as[H|[H|[->| ->]]].
* now left.
* right;change scratchStart with(w2n Yy)in H;lia.
* right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy<=w2n ev)in Low;lia.
* right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy<=w2n ev)in Low;lia.
Qed.

Theorem Ygpd(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yh3 s ev ->YER s ev rec ->Ycp s ev rec ->Ycp t ev rec.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)E Flow)as(u & SetData & Push).
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu & Vu).
pose proof(YP _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YgVo s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yh3 u ev)by(unfold Yh3,Ybh in *;rewrite !Keep by auto;exact Fit).
intros Log Full.
pose proof(YarV s u ev rec(fun i J=>Keep i ltac:(tauto))Log)as L.
pose proof(YkMR s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData Full)as F.
destruct Q as[->| ->].
- exact(YeoS u t[YWd 0]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
- exact(YeoS u t[YWd 1]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
Qed.

Theorem Yiim(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in

mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YER s ev rec ->Ycp s ev rec ->Ycp t ev rec.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros Log Full.
assert(Lx:YER x ev rec).
{ refine(YarV s x ev rec _ Log);intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia. }
assert(Fx:Ycp x ev rec).
{ pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(YmX s x ev rec Full Dx _ _);[intros low;rewrite G;auto|].
intros a A;exact(Clear a(YfL1 s ev rec hp a Full Fr H A)). }
change(Ycp(Yl t)ev rec);rewrite End.
exact(YeoS x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Lx Fx Push Flow).
Qed.
End Qa5L.

Module Qdzn.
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
Import QDE Qa2 QuS QZ Qap QbV Qf7 QacI Qbw QaE QQ QJ QN Qad QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YkFO(s t:S)ev rec r:
mapped s ->YG ev ->YD s ev ->
evaluate(YiF,s)=(r,t) ->Ycp s ev rec ->Ycp t ev rec.
Proof.
intros M Fe Ev Run Gi.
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
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbD _ _(Ybw(strlit "heap_ptr")8)YiF
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(YmX s t ev rec Gi Dom _ _).
- intros low(h & Ph & B);exists h;split;[unfold Yo;rewrite HK2;exact Ph|exact B].
- pose proof Gi as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros a A;apply HK.
destruct(YaI9 s ev rec hp a(Yev _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qdzn.

Module Qbuo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaSl QT Qah QU Qce Qm5 Qap Qf7 QaE QR8 Qdf QQ Qab Qaf Qbb8 QJ Qbv Qac Qag Qj6 Qkr QbmP QN QaO Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
 

Lemma Ydw6 {F}(x y:state 64 F)parent prev:
mapped x ->mapped y ->Yx y=Yx x ->
Ycp x parent prev ->Ycp y parent prev.
Proof.
intros M N Data Full.
refine(YmX x y parent prev Full(Yzc x y M N)_ _).
- intros low;rewrite(f_equal snd Data:globals y=globals x);auto.
- intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.

Theorem YdSN {F}(start s t:state 64 F)parent prev hp:
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
reached Yc0 start Yrt s ->Ycp s parent prev ->
evaluate(Yrt,s)=(None,t) ->Ycp t parent prev.
Proof.
intros M Fr Ev Hp Limit At Initial Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(I:=fun u:state 64 F=>forall x:state 64 F,mapped x ->Yx x=Yx u ->Ycp x parent prev).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data Old a Ma E;apply Old;[exact Ma|now rewrite E]. }
refine(Yb6S Yc0 start I YbgX YUN Same eq_refl _ s None t At _ Run Logic.I t(YP _ _ _ _ Run Ms)eq_refl).
2:{ intros a Ma E;exact(Ydw6 s a parent prev Ms Ma E Initial). }
unfold YUN,Yb20;cbn[fst snd];apply YadS.
- apply YaYm;[exact Same|reflexivity|].
intros x body ls rt r z Site Before Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached Yc0 start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(YaxH start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ydxa en z parent prev entry cursor rv(Before en Mx eq_refl)Mx Fr H Hi Earg Lg Body)as Post.
intros a Ma E;exact(Ydw6 z a parent prev(YP _ _ _ _ Body Mx)Ma E Post).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(YmM 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YBX F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qbuo.

Module Qdzo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qnr QK1 QaB Qbuo QaSl QY QoZ QT Qah Q82 Qce Qm5 QZ Qap Qf7 Qak QacI QaE Qdf QQ Qab QaH Qsl Qaf QJ Qag QbA Q3t Qkr QN Qay QaO QaxV Qhz Qad Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match Ywg with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

Lemma YkG1(start s t:S)parent previous hp rv:
mapped start ->YG parent ->YD start parent ->Yo start hp ->w2n hp<=w2n Yy ->
reached Yc0 start YSV s ->Yo s hp ->aligned 3 hp ->Ycp s parent previous ->
evaluate(YSV,s)=(Some(panSem.Return rv),t) ->Ycp t parent previous.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Ybqa _ _ _ _ _ _ _ _ _ At Run)as(x1 & u1 & A1 & B1 & Me1 & G1 & D1 & E1).
destruct(Ybqa _ _ _ _ _ _ _ _ _ A1 B1)as(x2 & u2 & A2 & B2 & Me2 & G2 & D2 & E2).
destruct(Ybqa _ _ _ _ _ _ _ _ _ A2 B2)as(x3 & u3 & A3 & B3 & Me3 & G3 & D3 & E3).
destruct(Ybqa _ _ _ _ _ _ _ _ _ A3 B3)as(x4 & u4 & A4 & B4 & Me4 & G4 & D4 & E4).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq Yrt Ywg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Yc0 start(Seq Yrt Ywg)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(Ydl Yrt Ywg _ _ _ ltac:(intros a b v E;exact(YfQ Yrt eq_refl a b _ E))B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.

pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(YcM _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")Yme Yc0=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(Ya0E _ _ _ _ _ _(Ydy mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaB union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YoG in End;subst u4.
destruct(YaQ YI union_site b)as(j & W).
destruct(YBG _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached Yc0 start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).

assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yajn start en parent dst(proj1 M)Ev AUbody D)as(caller & _ & Mem & _ & Eq).
assert(Target:Yj en parent 136=panSem.Word dst).
{ unfold Yj;rewrite Eq,Mem;apply QbA.loaded_word. }
assert(Fe:Ycp entry parent previous).
{ refine(YmX s entry parent previous Full eq_refl _ _);intros;assumption || reflexivity. }

pose proof(YdSN start entry mid parent previous hp M Fr Ev Hp Hi ALoop Fe Loop)as Pmid.
destruct(Y9X Yrt entry mid hp None ltac:(vm_compute;reflexivity)Men H Al Hi Loop Logic.I)
as(cursor & Ptr & Align & Span).
assert(Fen:Ycp en parent previous).
{ refine(YmX mid en parent previous Pmid De _ _).
- intros low;rewrite Ge;auto.
- intros a Own;apply Cell.
destruct(YaI9 mid parent previous cursor a(Yev _ _ _ Pmid)Fr Ptr Own)as[->|[->|Low]].
+ intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+ intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+ intro Eq0;subst a;pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M AUbody)as Me.
pose proof(YlFD en fin parent previous dst val Me Fr D Target Fen Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
refine(Ydw6 fin t parent previous(YP _ _ _ _ Body Me) (YP _ _ _ _ Run Mu)_ Post).
unfold Yx;now rewrite Mt,Gt.
Qed.
End Qdzo.

Module Qcbt.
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
Import Qnr Qbuo Qdzo Qr1 QY QT QU Qm5 QZ Qap Qf7 QacI QQ QqM Qab QaH Qbq QJ Qag QaS Q3t Qaa QN QyE Qay Qbpo QKb Qhz Qad Qbl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yc6n(s t:S)parent prec hp0 child:
mapped s ->YG parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->
Yo s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->Ycp s parent prec ->
evaluate(Yc0,s)=(None,t) ->Ycp t parent prec.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbQ9 Yc0 s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaQ YI Yc0 s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & Lk & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=YaLl s child)in *;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:Yali parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,YaLl;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdbN en z parent child rv(proj1 Me)Evc Chc Sep)as(u & last & Cut & Mz & Gz & Dz & Bz & Cu & _ & At & _).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Yca en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yn _ _ _ _ _ _ Visit At)as Au.
destruct(Yccd s u parent child YSV(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep & G & _ & _).
pose proof(YbN _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.

pose proof Fr as(Pf & _ & _);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YzZ parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YzZ parent(parent+n2w 136)%w /\YzZ parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaG low(globals s) ->YaG low(globals u))by(intros low Lw;unfold YaG in *;rewrite G;exact Lw).

assert(KO:forall a,YdW s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YaI9 s parent prec hp0 a(Yev _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(YmX s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yo u hp0)by(unfold Yo;rewrite G;exact H0).
pose proof(YkG1 s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as Post.
refine(Ydw6 last _ parent prec(YP _ _ _ _ Cut(path_mapped _ _ _ _ Ms Au)) (YP _ _ _ _ Run Ms)_ Post).
unfold Yx;cbn[set_locals memory globals];rewrite Mz,Gz;reflexivity.
Qed.
End Qcbt.

Module QcJB.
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
Import QaA Qam0 Qcbp Q8i QadU Qas QgW Qcj QFK QY QT Qyl QX0 QU QsA Q6d QBk QuS QZ Qap QaE Qm4 Qbr QQ QwA Qqk Qbf9 QaH Qcf QaG QmP QaR QN Qaq Qay QBl Qai0 Qad QRe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgUT(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a h,Yo s h ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
destruct(Ye09 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

intros a h H Bound.
destruct Step as[Ptr _ _ Span _ _ _ _ Older].
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
change(w2n Yy)with scratchStart in Span.
rewrite(Keep a ltac:(lia));exact(Older a Bound).
Qed.

Theorem Yiip(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.

Lemma YkTc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall owns,YZ s bs tx msg fence first owns ->
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call L owns Rt b len a Held Cell.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Debit).
set(R:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Yp6 s bs tx msg fence first owns R Rt L)as Rc.
destruct(YagV en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(Yh5 s en bound child account storage eq_refl Access)Links
(Yiz s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)
as(_ & Post & Keep & _).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End QcJB.

Module Qdzp.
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
Import QbYB Qtj Qcvc Qc26 QbKx Qcvb Q8i QadU QabO Q9E Qas QY Qyl Qah QU QBk QTm Qce Qcz Qow QuS Qm5 QZ Qap QbV Qf7 Qbw QaE Qm4 QJ8 QQ Qqk QTV QJ Qac QeX QN Q8r Qai0 QcE.
Import QaTh Qa5L Qdzn Qcbt QQd.
Import Qckh Qc25 QcJB Qbpz Qaq Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfJP(en s last:S)result parent prev child empty bs tx msg fence first(Q:word 64->Prop):
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcz.finish_body en YdO s ->
YG parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->
(forall p x v o,Yl x=Yl s ->Ya x(strlit "child")child ->
((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw)) ->
reached Qcz.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\YU6 en v parent /\Ycp v parent prev /\(forall q,YcZu en parent bs tx msg fence first q ->Q q ->memory v q=memory en q)) ->
(exists rv,result=panSem.Return rv) /\YU6 en last parent /\Ycp last parent prev /\(forall q,YcZu en parent bs tx msg fence first q ->Q q ->memory last q=memory en q).
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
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
destruct(YbES Qcz.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as(E0 & Live & Packet & Keep).
destruct Cases as[(-> & Release & rv & Return)|(E & -> & _)];[|congruence].
split;[now exists rv|].
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YP _ _ _ _ Run M)as Mt.
split;[refine(slots_after en v last parent Live _)|].
2:{ split.
2:{ intros q Old Sel;rewrite(YgRY t last parent _ Mt Fr Ev Release q(YdIs en parent bs tx msg fence first q Old)).
rewrite(f_equal memory Frame:memory t=memory v);exact(Keep q Old Sel). }
refine(YkFO t last parent prev _ Mt Fr Ev Release _).
change(Ycp(Yl t)parent prev);rewrite Frame;exact Packet. }
intros i I;unfold Yj;rewrite <-(f_equal memory Frame:memory t=memory v).
refine(YgH YiF t _(proj1 Mt)_(YiF,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Y8O as(Calls & Glob & Checked).
apply(YAI _ _ _ _ _ _(proj1 Mt)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Checked).
intros j[<-|[]]Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem Yijo(head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YkO u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
Ycn u bs tx msg fence first[(parent,previous)] ->Ycp u parent previous ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
YER u parent previous ->o=None /\YU6 u v parent /\Ycp v parent previous /\Ybtt u v parent bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(YP _ _ _ _ Succ Mu)as Mc.
intro L.
pose proof(Yfb3 bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu Logs Fu Succ)as S0.
destruct(creation_result_slots c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok)as(E & End).
split;[exact E|split;[exact(Yalr u c v parent S0 End)|]].
split.
2:{ intros q Old.
rewrite(Yiip c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok q
(YdIs u parent bs tx msg fence first q Old)).
destruct Old as(owns & b & len & (h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
& Held & _ & (Lo & Hi) & BeforeParent).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(H & _).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(Bounds b len Held)as(_ & _ & Limit).
refine(Yaxx u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm Lay Succ q _).
right;split;[lia|];intros d k Alloc;left;specialize(BeforeParent d k Alloc);lia. }
refine(Yiim c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok
(YarV u c parent previous S0 L)_).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(H & Al & Max & _).
exact(Yc6n u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Qdzp.

Module Qdzq.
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
Import QaA QDE QL4 QgW Qcj QFK QT QX0 Qa2 QU QsA QZ Qap Qf7 QQ Qqk Qbf9 QaH QeX QjA QaG QmP QN Qay Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.

Lemma YkTb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s bound child account storage ->Ybf s child msg ->
evaluate(Yht,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall p r,YG p ->Ycp s p r ->Ycn s bs tx msg fence first[(p,r)] ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ycp t p r.
Proof.
intros M Ch Fr Access Links Call L p r Fp Full(owns & Rt & Res)High.
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
assert(Heap:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbD _ _(Ybw(strlit "heap_ptr")10)Yht
ltac:(vm_compute;reflexivity)s t _(proj1 M)Call). }
refine(YmX s t p r Full(proj1(evaluate_invariants _ _ _ _ Call))_ _).
- intros low(h & Ph & B);exists h;split;[unfold Yo;rewrite Heap;exact Ph|exact B].
- intros a Own.
pose proof(Yev s p r Full)as Pair.
destruct(YxU s p r hp a Pair Fp H Own)as[Old|[Band|[->| ->]]].
2:{ apply High;lia. }
2,3:apply High;pose proof Fp as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
destruct(YIC s p r hp a Pair Fp H Own Old)as(b & len & Seg & Cell).
pose proof(proj1(Res p r(or_introl eq_refl)b len Seg))as Held.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaQ YI(Yh guestFn_rollback_child_access)en)as(k & Debit).
set(R:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Yp6 s bs tx msg fence first owns R Rt L)as Rc.
destruct(YagV en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(Yh5 s en bound child account storage eq_refl Access)Links
(Yiz s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)
as(_ & Post & Keep & _).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End Qdzq.

Module Qc27.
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
Import QDE Q1H Qbnx QaTh Qa5L Qdzq Q8i Qas QgW Qcj QY QU QBk QZ Qap Qf7 QacI QaE QbQ Qm4 Qpb QQ Qqk QaH QeX QN Qay QV2 Qad Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YfW6(s u v:S)child parent previous o:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Ycn u bs tx msg fence first[(parent,previous)] ->YER u parent previous ->
Ycp u parent previous ->Ycp v parent previous.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_ & Ja & Ia & _ & High & _).

intros Res Log Full.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p).
{ injection View as Mem Dom Be;intros;rewrite Mem;now apply High. }
assert(Fa:Ycp a parent previous).
{ injection View as Mem Dom Be.
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YkTb u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru(Ym7 s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))
parent previous Fr Full Res Keep). }
pose proof(YP _ _ _ _ Roll Mu)as Ma.
pose proof(YKC a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Wc.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ord:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
refine(Ygpd c v Yy8 parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
- refine(YarV u c parent previous _ Log).
intros j J;unfold Yj;rewrite Wc.
+ apply Keep;rewrite Ord by lia;lia.
+ intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Ord in Eq by lia;lia.
- refine(YmX a c parent previous Fa(proj1(evaluate_invariants _ _ _ _ Account))_ _).
+ intros low(h & Ph & B);exists h;split;[unfold Yo;rewrite(Y5v a c None _(proj1 Ma)Account);exact Ph|exact B].
+ pose proof Fa as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Own;apply Wc;intros i I Eq;subst q.
destruct(YaI9 a parent previous hp _(Yev _ _ _ Fa)Fr H Own)as[E|[E|E]];
try apply(f_equal w2n)in E;cbn in I;rewrite !Ord in E by lia;lia.
Qed.
End Return.
End Qc27.

Module Qdzr.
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
Import QaKh Q1H Qtj QaXU Qpa Qbnx Qcvc Qcbt Qc27 QaTh Qa5L Q9E QbM Qas QY QU QuS QcW QZ Qf7 Qcc QaE QbQ Qm4 QaD QQd QQ QKc QOg QwA Qqk QTV Qac Qni QeX QN QdO Qet Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhvR(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Ycp v parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
assert(Lu:YER u parent previous).
{ pose proof(proj1(proj1(proj1 Bx)))as(_ & All).
destruct(All child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(YarV x u parent previous _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yj;rewrite Mem;apply(proj1 Prot).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Which as[->| ->].
- exact(YfW6 bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow Cu Lu Pu).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

refine(Ygpd c v YtA parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
+ refine(YarV u c parent previous _ Lu).
exact(Yfb3 bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ).
+ destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Max & _).
exact(Yc6n u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Return.
End Qdzr.

Module Qc28.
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
Import Q1H Qbnx QcJB Q8i Qas QgW Qcj QY Qa2 QU QBk Qap QaE QbQ Qm4 Qpb QQ QgR Qqk QaH QaR QN Qaq Qay QV2 Qad Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YfXc(s u v:S)child parent previous o:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->YkO u parent previous ->
Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(Yji,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall owns,YZ u bs tx msg fence first owns ->
forall b len q,owns b len ->YA b len q ->memory v q=memory u q.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_ & Ja & Ia & _ & High & _).

intros owns Rt b len q Held Cell.
pose proof Rt as(h & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds b len Held)as(_ & _ & Limit).
assert(Below:w2n q+8<=w2n h)by(unfold YA in Cell;lia).
change(w2n h<=scratchStart)in Max.
assert(Keep:memory a q=memory u q).
{ injection View as Mem Dom Be.
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YkTc u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru(Ym7 s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))
owns Rt b len q Held Cell). }
pose proof(YP _ _ _ _ Roll Mu)as Ma.
assert(Hc:Yo c h).
{ unfold Yo;rewrite(Y5v a c None _(proj1 Ma)Account).
rewrite(YbD _ _(Ybw(strlit "heap_ptr")10)Yht
ltac:(vm_compute;reflexivity)u a _(proj1 Mu)Roll);exact H. }
rewrite(YgUT c v Yy8 parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q h Hc Below).
rewrite <-Keep;apply(YKC a c parent None(proj1 Ma)(proj1(proj1 Ia))Account).
intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia].
Qed.
End Return.
End Qc28.

Module Qdzs.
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
Import QaKh Q1H QbYC Qtj QaXU Qpa Qbnx Qc28 QcJB Q9E Qbpz QbM Qas QY QU QuS QoU QcW Qf7 Qcc QaE QbQ Qm4 QaD QQd QQ QKc QOg QwA Qqk QTV Qac Qni QeX QmP QaR QN Qaq QdO Qet QaxV Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YhvY(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall owns,YZ s bs tx msg fence first owns ->
forall b len q,owns b len ->YA b len q ->
(forall d k,YcJ s parent d k ->w2n b+len<=w2n d) ->
memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
intros owns Rt b len q Held Cell BeforeParent.
assert(Ru:YZ u bs tx msg fence first owns).
{ refine(Yiz s u _ _ _ _ _ _ Rt Dom Byte _(fun a _=>ltac:(now rewrite Mem))).
intros k I;apply Keys;right;exact I. }
rewrite <-Mem.
destruct Which as[->| ->].
- exact(YfXc bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow owns Ru b len q Held Cell).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Max & _).
destruct(YabK u c hp Mu H Al Max Succ)as(top & Pt & _ & Span).
assert(Below:w2n q+8<=w2n hp).
{ destruct Ru as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(Bounds b len Held)as(_ & _ & Limit);unfold YA in Cell;lia. }
rewrite(YgUT c v YtA parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q top Pt ltac:(lia)).
refine(Yaxx u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu hp old fresh warm L Succ q _).
right;split;[exact Below|];intros d k Alloc;left.
specialize(BeforeParent d k(YbTO u s parent d k(eq_sym Mem)Alloc)).
unfold YA in Cell;lia.
Qed.
End Return.
End Qdzs.

Module Qdzt.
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
Import QaKh Qcj4 Qtj QaXU Qpa Qcvc Qc26 QbKx QTz Qcz QaD QQ QalU Qac QN.
Import Qf7 Qdzr.
Import Qckh Qdzs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem YjGE(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yq9 x en child rec parent prev kind message rest ->YjD x en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped en ->G en ->Y7i bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(exists rv,result=panSem.Return rv) /\YU6 en z parent /\Ycp z parent prev /\Ybtt en z parent bs tx msg fence first.
Proof.
intros G Bx(Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).

change((exists rv,result=panSem.Return rv) /\YU6 en(Yl z)parent /\Ycp(Yl z)parent prev /\Ybtt en(Yl z)parent bs tx msg fence first).
rewrite <-End.
refine(YjGw en u last result parent prev kind bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YcQq head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
destruct(accounting_slots bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm)as(N & Slots).
split;[exact N|split;[exact Slots|]].
split.
+ exact(YhvR bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
+ intros q(owns & b & len & R & Held & _ & Cell & Gap0).
exact(YhvY bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm owns R b len q Held Cell Gap0).
Qed.
End Return.
End Qdzt.

Module Qcvd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QlV QcH QaFi QaHy QblE QalQ Qr2 QvN Qtj Qb9 Qpa Q8L Qvg Qbdt Qas QY Qah QU QAU Qjq QuV Qp7 QaKA Qr3 QaD Qj8 QQ Qac QbW Qi8 QaG QN Qaq Qar Qmd Qad.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate Yi.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R := (fun s prior=>YqY s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Lemma YgQP prior e w:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl e=Yl x ->witer Qj8.journal_guard Qj8.journal_body e w ->Yl y=Yl w ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Fe W Fw Rm.
apply(YHZ w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YHZ x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yak2 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

End Replay.

Import Parameters.
Theorem YllC {F}(start x y e w:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Yl e=Yl x ->witer Qj8.journal_guard Qj8.journal_body e w ->Yl y=Yl w ->
be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
YjD x y ->YHF x y log ->
Yb1 x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
exists ws item,YaA x ws item /\YaA y ws item /\YjX pl bs msg item.
Proof.
intros M Low Before After Ord Fe W Fw Byte Key(_ & _ & Dom & Mono)Pass Preserve
(ws & item & L & Work & PW & Placed & Loc & C & Gap & prior & (rn & State) & Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Yma ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YDR x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YgQP x y bs pl rows n bo arr tx log address builder msg fence first prior e w M ltac:(lia)Ord Low Reg Before After Fe W Fw Rx)as Ry.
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
{ intros b len O.
refine(Ya8j x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(Ya6 x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ exact(Away _ _ _ _ E Seg).
+ pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YS,early,span in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+ pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YS in *;tauto. }
assert(New:YaA y ws item).
{ pose proof Ry as(_ & _ & _ & _ & _ & _ & (stop & os & fs & wm & Ptr & Align & Bound & _) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yh4 x y hp stop ws item Cache Grow Key Dom Byte _).
+ intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YNO y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YS in *;tauto.
Qed.

Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Theorem YfKR(start x y:state 64 F)kb p:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(p=YXw \/
(p=Yco /\exists child,Ya x(strlit "kind")(n2w 2) /\
Ya x(strlit "child")child /\Yj x child 160<>panSem.Word(n2w 0))) ->
evaluate(p,x)=(None,y) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\
exists ws item,YaA x ws item /\YaA y ws item /\YjX pl bs msg item.
Proof.
intros M Gx Lx Fit Before After Low Ord Which Run Layout.
assert(Path:exists e w,Yl e=Yl x /\
witer Qj8.journal_guard Qj8.journal_body e w /\Yl y=Yl w).
{ destruct Which as[->|(-> & child & K & Ch & Flag)].
- exact(Yarn x y M Run).
- exact(YaNQ x y child M K Ch Flag Run). }
destruct Path as(e & w & E & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y e w M Gx Lx Fit Before After Low Ord E W T)as((_ & Pres) & Prot & _ & _ & Pass).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(YllC start x y e w bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
M Low Before After Ord E W T Byte _ Prot Pass Pres Layout).
refine(Yao _ _(proj1 decoder_keeps_ws) (p,x)(proj1 M)_ _ _ Run).
destruct Which as[->|(-> & _)];vm_compute;reflexivity.
Qed.
End Restore.
End Qcvd.

Module QcJC.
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
Import QaA QaFi Qcvd QalQ QasL QCE QT QzN Qp7 QatP QoU Qap Qr3 QaD Qj8 QQ Qac QbW Qi8 QaR QN Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate Yi.
Lemma YiNR {F}(p x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YcJ p parent b len ->YEC x tx log b len.
Proof.
intros(prior & Rm & Fl & Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.

 
Lemma YiNQ {F}(p s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->Yat(YcJ p parent)r) ->
packet_live p s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Ya6 s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Lemma Yc0Y {F}(p x en e w:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl e=Yl x ->witer Qj8.journal_guard Qj8.journal_body e w ->
Yl en=Yl w ->YHF x en log ->
(forall b len,YcJ p parent b len ->
exists owns,YZ x bs tx msg fence first owns /\owns b len) ->
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live p en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
(forall b len,YcJ p parent b len ->forall a,YA b len a ->memory en a=memory x a).
Proof.
intros M Tx Ord Low Regs Before After E W T Pass Own(prior & Rm & Fl & Clear).
assert(Keep:forall b len,YcJ p parent b len ->
Ybl2 en log b len(YfM prior) /\
forall a,YA b len a ->memory en a=memory x a).
{ intros b len Old.
destruct(Own b len Old)as(owns & Rt & O).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(Sep:YEC x tx log b len).
{ apply(YiNR p x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(YaSg x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(YfM prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
exact(Pass b len _ Lo Size FitAll G). }
split;[|intros b len A;exact(proj2(Keep b len A))].
exists prior;split;[|split;[exact Fl|]].
- exact(YgQP x en bs pl rows n bo arr tx log address builder msg fence first prior e w
M Tx Ord Low Regs Before After E W T Rm).
- intros hp r Hp Ready Reg b len c k Alloc Seg.
exact(YfeI en log b len _ hp r(proj1(Keep b len Alloc))Hp Ready Reg c k Seg).
Qed.

Lemma YdKE {F}(p x y:state 64 F)parent child bs pl rows n bo arr tx log address builder msg fence first lo:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG child ->YLC x y child ->
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros Before After Fr R Live.
pose proof R as(G0 & D & B & W).
destruct(YJ1 p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)
as(L & Rx & Apart).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & Al & Cap & _) & _) & _).
refine(YiNQ p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ Apart).
refine(Yv0 x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Rx _ ltac:(intros;now rewrite G0)Before After).
constructor;[exact H|unfold Yo;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(Y6p _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
End QcJC.

Module Qdzu.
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
Import QaA QaFi QaHy QcJC QblE Qab5 Qae7 Q2r Qr2 Qtj Qas QY QT QU QOw Q7q QAU QTF Qjq Qcz QatP QoU Qap QaE Qoj QaD QQ QJ Qac QaS QaR QN Qaq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>YZ v bs tx msg fence first(YcJ origin parked).
Local Lemma journal_region:YR bs pl rows n bo arr tx log builder fence first log YH.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.

Let LowFrame:=fun x y:state 64 F=>
(forall low,YaG low(globals x) ->YaG low(globals y)) /\
(forall b len,YcJ origin parked b len ->forall a,YA b len a ->
w2n a+8<=scratchStart ->memory y a=memory x a).

Theorem YhXv(s en z h last t:state 64 F)child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
Good s ->Own s ->LowFrame s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(YbNC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Yb8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).
destruct(Yarn h u Mh Restore)as(e & w & E & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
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
assert(Rt:YZ h bs tx msg fence first(YcJ origin parked)).
{ exact(proj1(YdQv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O). }
pose proof(proj2(Yc0Y origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
Mh ltac:(lia)Ord Low journal_region Before After E W T Pass
(fun b len A=>ex_intro _ _(conj Rt A))
(YdKE origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior)))as Words.
split.
- rewrite(proj1 Change),<-(proj1 Fee);exact(proj2(proj2(proj2 High))).
- intros b len A a Cell L;rewrite(Y6p _ _ _ Fr Change a L),(Words b len A a Cell).
exact(Y6p _ _ _ Fr Fee a L).
Qed.

Theorem YfOh(s en mid:state 64 F)child message empty:
code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s Yco en ->Ya en(strlit "kind")(n2w 2) ->
Ya en(strlit "child")child ->Ya en(strlit "msg")message ->
evaluate(Yco,en)=(None,mid) ->
Good en ->Own en ->returned_deposit s en mid child message \/LowFrame en mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YaNQ en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_ & High & _ & _ & Pass).
split;[exact(proj2(proj2(proj2 High)))|].
intros b len Alloc a Cell L.
exact(proj2(Yc0Y origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass(fun c k T=>ex_intro _ _(conj O T))La)b len Alloc a Cell). }
destruct(YaqP _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhXv en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qdzu.

Module Qc29.
Import Qcs Qdj.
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
Import Qpf QGw QaKh QbOT Qa4p QaG2 Qr2 QbO7 QcjR Qtj Qada Qafz QeD Q6g QGm Qpa Qcvc Qdzp Qdzt QbKx Qcvb QabQ Q8i QadU QTz QdA QbM Qas QY QT Qcz Qan QZ QaE QbQ Qm4 Qpb QQ QKc QOg Qa6 Qai Qcf QJ QaS Qni QN QdO QG Qet QdZ Qae.
Import Qf7.
Import Qdzu QaTh Qa5L Qc27 QbKy QbGT Qb9 Qae7 QK1 Qxg Qt3 QatP Qvg QaD Qac.
Import Qckh Qc28 Qax2 QoU QaR Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YeP8(s:S) (rest:list(word 64*word 64))bs tx msg fence first q:Prop:=
exists p pr b len,List.In(p,pr)rest /\YZ s bs tx msg fence first(YcJ s p) /\
YcJ s p b len /\YA b len q.

Definition Yb18(s z:S)parent rest bs tx msg fence first:Prop:=
forall q,YcZu s parent bs tx msg fence first q ->YeP8 s rest bs tx msg fence first q ->
memory z q=memory s q.

Theorem YiIK(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->YkO s parent prev ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YcsI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YYQ s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
YER s parent prev ->
(exists rv,result=panSem.Return rv) /\YU6 s z parent /\Ycp z parent prev /\Yb18 s z parent rest bs tx msg fence first.
Proof.
intros M Bank(Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink)Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed)Fail Fit Before After LogLow Addr Tail LogPlace.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Frame).
assert(Ae:YD en child)by(change(YD(Yl en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
pose proof(YaQ8 s bs tx msg fence first parent prev[]Chain Rlog)as Own0.
destruct(YfOh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parent
s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parent Frame
(Tail parent prev(or_introl eq_refl)))
(Ya1 s en bs tx msg fence first Frame _ Own0))as[Bad|(Grow & LowCells)];[contradiction|].
pose proof(Ybjz s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(YJ6 child a Fc(or_intror L)))).
assert(St:Ya0 mid child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YaJW s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(YyU s en mid bs tx msg(Yx8 s en bs tx msg Frame)Replay
(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:Yez bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-.
exact(Y6o s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y6o s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YP _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U : globals u=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }

change((exists rv,result=panSem.Return rv) /\YU6 s(Yl z)parent /\Ycp(Yl z)parent prev /\Yb18 s(Yl z)parent rest bs tx msg fence first);rewrite <-End.
refine(YfJP s u last result parent prev child ew bs tx msg fence first(YeP8 s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yab x parent).
{ apply(Yio mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Ye2 mid parent prev));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }

destruct(YfXb bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(E0 & Slots).
split;[exact E0|split].
2:{ pose proof(YahC s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
split.
2:{ intros q Old(park & pr0 & b & len & InRest & Own & Alloc & Cell).
destruct(YfOh head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s park
s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en park Frame
(Tail park pr0(or_intror InRest)))
(Ya1 s en bs tx msg fence first Frame _ Own))as[Bad|(_ & Cells0)];[contradiction|].
rewrite(YfXc bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok _((proj1(proj2(proj2(proj2 Ix0))))_ Own)
b len q Alloc Cell).
rewrite MemX,(Cells0 b len Alloc q Cell(YdIs s parent bs tx msg fence first q Old)).
now rewrite(f_equal memory Frame:memory en=memory s). }
assert(GrowX:forall low,YaG low(globals s) ->YaG low(globals x)).
{ intros low Bound;rewrite(f_equal globals Frame:globals en=globals s)in Grow.
destruct(Grow low Bound)as(h & H & B);exists h;split;[|exact B].
rewrite(f_equal globals X:globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
assert(Dx:memaddrs x=memaddrs s)by exact(eq_trans(f_equal(@memaddrs _ _)X)
(eq_trans(proj1(evaluate_invariants _ _ _ _ Pre))(f_equal(@memaddrs _ _)Frame))).
assert(KeepLow:forall b len,QjA.Yef s parent b len ->
forall a,Qaq.YA b len a ->QqM.YdW s parent a ->memory x a=memory s a).
{ intros b len Rel a C W;rewrite MemX,(LowCells b len(or_introl Rel)a C).
- now rewrite(f_equal memory Frame:memory en=memory s).
- destruct(YF1 s parent prev b len a(Yev _ _ _ Pk)Rel C)as(h & _ & Bound & Cap).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(Ybdm s x bs tx msg fence first parent prev Fr Dx GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)KeepLow)as(Cx & Px & _).
refine(YfW6 bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Cx _ Px).
refine(YarV s x parent prev _ LogPlace);intros i I;unfold Yj;rewrite MemX;apply Slot;lia. }
refine(Yalr s mid y parent _ Slots).
intros i I;apply Slot;lia.
Qed.

Theorem YjOU input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
YtW s child rec ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YER s parent prev ->
(exists rv,result=panSem.Return rv) /\YU6 s z parent /\Ycp z parent prev /\Yb18 s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow LogPlace.
destruct(YcZe input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YJ6 child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U : globals u=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }

change((exists rv,result=panSem.Return rv) /\YU6 s(Yl z)parent /\Ycp(Yl z)parent prev /\Yb18 s(Yl z)parent rest bs tx msg fence first);rewrite <-End.
refine(YfJP s u last result parent prev child ew bs tx msg fence first(YeP8 s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yae true::Yie) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YuC;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YahC s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaG low(globals s) ->YaG low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ybdm s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(Yad8 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own & Fl).

assert(Lx0:YER x parent prev).
{ refine(YarV s x parent prev _ LogPlace);intros i I;unfold Yj;rewrite MemX;apply Slot;lia. }
destruct(Yijo head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok Lx0)as(E0 & Slots & PacketY & KeepY).
split;[exact E0|split;[refine(Yalr s x y parent _ Slots)|split;[exact PacketY|]]].
2:{ intros q Old _.
refine(YjQF s x y parent bs tx msg fence first(proj1(proj2(proj2(proj2 Ix0))))_ _ KeepY q Old).
- refine(YZX s x child parent prev _ Fr Ahead Pk).
intros a Bound;rewrite MemX;apply Hi;[destruct Fc as(Pf & _);lia|exact Bound].
- intros a(owns & b & len & Rt & O & H & C & _);rewrite MemX;exact(LowCells owns Rt b len O H a C). }
intros i I;unfold Yj;rewrite MemX;apply Slot;lia.
Qed.

Theorem YjPc input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
Ycx bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YER s parent prev ->
(exists rv,result=panSem.Return rv) /\YU6 s z parent /\Ycp z parent prev /\Yb18 s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LogPlace.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold YD in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo & Hi & _);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:Ycx bs tx msg fence first s child).
{ refine(YaQM bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YjOU input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LogPlace).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem Yk5m input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
(kind=n2w 2 ->Ycx bs tx msg fence first before child /\Yj before child 112=panSem.Word message) ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
YkO s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
YYQ s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
(exists rv,result=panSem.Return rv) /\YU6 s z parent /\Ycp z parent prev /\Yb18 s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary Tail.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ enough(H:(exists rv,result=panSem.Return rv) /\YU6 s z parent /\Ycp z parent prev /\Ybtt s z parent bs tx msg fence first).
{ destruct H as(Rv & Sl & Pk & W);split;[exact Rv|split;[exact Sl|split;[exact Pk|]]].
intros q Old _;exact(W q Old). }
refine(YjGE bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
assert(LogPlace:YER s parent prev).
{ pose proof(proj1(proj1(proj1 Boundary)))as(_ & All).
pose proof Return as(Chain & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(All child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(YarV before s parent prev _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yj;apply(proj1 Protection).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(YjPc input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow LogPlace).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(YaVa start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(YiIK before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail Fit Before After Low Addr Tail LogPlace).
exact(YcYc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qc29.

Module Qc3a.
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
Import Qma QaA QbYx QalQ Qr2 Qazo Qpx Qbro Qax2 Qtj Q4v QbGT Qpa QTz QdA Qas QiR QoU Qoc Qcc QaE QaD Qpb QQ Qkv Qac QeX QN Qbh QnQ Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem YfDV(pre x ep en:S)child rec parent prev kind message rest:
mapped x ->G x ->G en ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl x=Yl pre ->clock x<=clock pre ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbL start pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
Yek bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->
Yq9 pre en child rec parent prev kind message rest ->
YYQ en((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
destruct(YmY bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(Ytk start pre x X Cut Buffer)as Bank.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:YaK x child rec((parent,prev)::rest)).
{ unfold YaK;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yim pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold YD in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros p pr I.
destruct(YcAi p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof(Yaba x ep en log Same Pass)as PassEnd.
assert(Single:Ycn x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(YaQ8 x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ylf _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:YoX x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(YZX x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
assert(Reg:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yc0X x ep en p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)
M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
intros b len Alloc;pose proof(Back b len Alloc)as Old.
split;[exact Old|exists(YcJ x p);auto].
Qed.
End Entry.
End Qc3a.

Module Qdzv.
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
Import QalQ QasL Qr2 Qazo Qpx Qbro Qtj Q4v Qpa QTz QdA Qas Qep QiR QoU Qf7 Qcc QaE Qr3 QaD Qpb QQ Qkv Qac QjA QN Qbh Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import alignment.

Local Opaque evaluate Yi.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem YiCQ(pre x ep en:S)child rec parent prev kind message rest:
mapped x ->G x ->G en ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl x=Yl pre ->clock x<=clock pre ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbL start pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
Yek bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->
Yq9 pre en child rec parent prev kind message rest ->
YxP en((parent,prev)::rest).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
destruct(YmY bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(Ytk start pre x X Cut Buffer)as Bank.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:YaK x child rec((parent,prev)::rest)).
{ unfold YaK;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yim pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold YD in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct Hentry as(H & _ & D & Grow).
refine(YccC x en root stack child rec _ h N Tl Ph D Grow _ _).
- intros a A;apply H;change(w2n Yy)with scratchStart;lia.
- intros p pr b len I Rel.
destruct(R p pr(or_intror I)b len Rel)as(O & _).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof Live as(prior & Rm & Fl & Clear).
assert(Old:YcJ x p b len)by(now left).
destruct(Bounds b len O)as(Lo & Size & Fit0).
pose proof(packet_journal x p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live Old)as Apart.
pose proof(YaSg x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(YfM prior)Rm Rt O Apart(fun _ T=>T) (fun top q P Ready0 Q d m S0=>Clear top q P Ready0 Q b len d m Old S0))as Group.
assert(FitAll:forall u,Yo x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yo in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit0. }
exact(proj2(Yaba x ep en log Same Pass b len _ Lo Size FitAll Group)).
Qed.
End Entry.
End Qdzv.

Module Qdzw.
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
Import Qma QaA QbYx QalQ Qr2 Qazo Qpx Qbro Qax2 Qtj Q4v QbGT Qpa QTz QdA Qas QiR QoU Qoc Qcc QaE QaD Qpb QQ Qkv Qac QeX QN Qbh QnQ Qae.
Import QZ Qc29 Qa1b QaGf Qckh Qf7 QjA QY Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qh5 QaR Qb9.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yj50 {F}(s t:state 64 F)ev parent previous:
YoX s t ev ->YG parent ->w2n ev+280<=w2n previous ->
Ycp s parent previous ->
forall b len,Yef t parent b len ->Yef s parent b len.
Proof.
intros Hi(_ & Roof & _)Gap(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YAS s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YkOt(start x en z:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
Yek bs tx msg fence first x ->
Yq9 x en child rec parent prev kind message rest ->
YjD x en ->Yb1 x en bs tx msg fence first ->
Yq6 x ->Yb18 en z parent rest bs tx msg fence first ->
forall p pr,List.In(p,pr)rest ->YaJb en z p.
Proof.
intros(Head & _)Ready Target Hentry Pass.
destruct(YmY bs tx msg fence first x x eq_refl Ready)as(_ & _ & Fields & _).
pose proof(proj1 Target)as Ch.
destruct Target as(_ & _ & _ & _ & Floor & Gap & Above & Fp & _).
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold YD in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros Order Kept p pr InRest b len Rel q Cell.
assert(I:List.In(p,pr)((parent,prev)::rest))by now right.
destruct(YcAi p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
assert(Single:Ycn x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros other h[Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(YaQ8 x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ylf _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:YoX x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(YZX x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
pose proof(Yd4 en bs tx msg fence first _ _ Back(Pass _ Own))as Re.
assert(Alloc:YcJ en p b len)by now left.
apply Kept.
- exists(YcJ en p),b,len;split;[exact Re|split;[exact Alloc|split]].
+ destruct Single as(o & Rt & R).
exact(proj2(R p pr(or_introl eq_refl)b len(Yj50 x en child p pr Hi Fr AboveP(Tl p pr I)b len Rel))).
+ split;[exact Cell|].
intros d k ParentAlloc.
exact(proj2(proj1(proj1(Order child rec _ Ch)))d k
(YZX x en child parent prev Hi Fp Above(Tl parent prev(or_introl eq_refl))d k ParentAlloc)
p pr InRest b len(Back b len Alloc)).
- exists p,pr,b,len;exact(conj InRest(conj Re(conj Alloc Cell))).
Qed.
End Qdzw.

Module Qdzx.
Import Qcs Qdj.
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
Import QGw QaKh QaW0 QbwU Qb3X QbYu Qr2 Qtj Q4v Qpa Qckg Qc24 Qc29 QT Qan Qdi Qa1 Qbj QaD Qa5 QQ Qa6 Qab Qai QJ Qaa QN QG QdZ.
Import QaGf QbgB.
Import Qc3a QaN.
Import QeD QY Qdzv Qdzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiLl input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->
Yek bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->
Yq6 pre ->
evaluate(YU,dec_clock pre)=(None,post) ->Yal Yap post=true ->
YbM(dec_clock pre)post j ->Yc6d pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Ord Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(Yj6T start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Ord Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaH _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YfDV start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
pose proof(YiCQ start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Packets.
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
refine(conj Room(conj Entry _)).
assert(Loc:kind=n2w 2 ->Ycx bs tx msg fence first pre child /\Yj pre child 112=panSem.Word message).
{ intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct(Yk5m input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary Tail)as(Rv & Sl & Pk & Keep).
refine(conj Rv(conj Sl(conj Pk(conj Packets _)))).
exact(YkOt start pre en z child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Sep Ready Return Protection Pass Ord Keep).
Qed.
End Qdzx.

Module QcJD.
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

Import Qpf QOF QbpP QbaZ Qr2 Qtj Qpa QbeQ QabQ QTz QdA QY Qh8 Qcz QZ Qdi Qa1 Qbj Qcc QaD Qa5 QQ Qxg Qt3 Qai QcO Qcf Qac QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdSD(x y:S):Prop:=
forall child rec p r tail,YaK x child rec((p,r)::tail) ->
Ya0 y p r /\ YtW y p r /\YtC y p r tail /\
exists l,YBC y p r l /\Yj y p 88=panSem.Word l.

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YkLZ(x y:S)lower j:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock x ->
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->Yt4 start x ->
YdSD x y ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
Yt4 start y.
Proof.
intros Mstart Base U0 P0 Time M Gx Lx Fit Small Before After Low Addr Bank Full Next Credit Run On Clean.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->Yt4 start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
pose proof Parent as(Chain & _ & _ & _ & Lo & ChildGap & Above & Fr & Gap & _).
destruct(Next child rec p r tail Chain)as(St & Ex & Pk & Slot).
assert(Placed:Yce y)by(exists p,r;refine(conj Fr(conj _(conj Gap St)));lia).
destruct(Ybyv en z y p r bs tx msg fence first Small(YP _ _ _ _ Call Me)Placed Suffix Exit)
as((_ & Obs & _) & _).
refine(YgU3 start x y lower child rec p r tail Mstart Base U0 P0 Time _ Full Chain _ St Ex Pk Slot).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock y<=clock x-1)in Ct;lia.
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia. }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QcJD.

Module Qdzy.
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

Import QoW Qb3W QbaZ Qr2 QhR Qtj Qpa QabQ QTz QdA QY Qh8 Qfq Qcz Qoc Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO QJ Qac QN QgS.
Import QiR.
Import QaKh Qa4s Qbir QbpP QaGf Q4v QTj Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qckg QcJD Qcc Qbh QaE.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yj6f(x y:S)hp j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YuN start x bs tx msg fence first ->
Yc6d x y ->
Yek bs tx msg fence first x ->Yq6 x ->Yo x hp ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->Ybj8 x z p hp) ->YdSD x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->YdSD x y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1 & R1 & Sp).
pose proof Current as(C2 & R2 & Sp2).
rewrite C1 in C2;injection C2 as <-;rewrite R1 in R2;injection R2 as <-.
pose proof(Ylb _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as <- <- <-.
destruct(Next child rec p r tail(proj1 Parent))as(St & Ex & _ & _ & Slot).
refine(conj St(conj Ex(conj _ Slot))).
exact(YkNi start x en z y child rec p r tail bs tx msg fence first hp
Full Next(proj1 Parent)Protection Read Old Heap Small(YP _ _ _ _ Call Me)Suffix
Exit
(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qdzy.

Module Qdzz.
Import Qcs Qdj.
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
Import QGw QaKh QbpP QaW0 QbwU QcjS Qb3X Qr2 Qtj Q4v Qpa QT Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qaa QN QG QdZ.
Import QbYu Qcu0 Qcu1 Qcu2 QaGf QbaZ Qdi Qbj Qa5 Qae Qad.
Import Qbis Qb9.
Import Qckg QcJD Qdzy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiLk input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->
Yek bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->Yq6 pre ->
Yc6d pre post ->
evaluate(YU,dec_clock pre)=(None,post) ->Yal Yap post=true ->
YbM(dec_clock pre)post j ->YdSD pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as Mp.
pose proof(YbGM input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp & o & f & w & Ptr & _ & Cap & _).
refine(Yj6f start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YfUt start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(YbY3 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
apply(YfZM en z parent h bs tx msg fence first).
refine(Ye5O input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0 & _ & _ & _ & H0 & _ & Limit & _);unfold Yo in H,H0;rewrite H in H0;injection H0 as <-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qdzz.

Module QdzA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ Qb9 Qpa Qa27 QTz QY Qgw Qia QZ Qap Qf7 QaE Qbp Qxg QTj QeX QjA QN Qbh Qjp QnQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma Yj52 {F}(s t:state 64 F)ev parent previous:
YoX s t ev ->YG parent ->w2n ev+280<=w2n previous ->
Ycp s parent previous ->
forall b len,Yef t parent b len ->Yef s parent b len.
Proof.
intros Hi(_ & Roof & _)Gap(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }

apply(YAS s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Lemma YkM1(start x en y:S)child rec parent prev rest kind message bs tx msg fence first:
YuN start x bs tx msg fence first ->Yt4 start y ->
Yq9 x en child rec parent prev kind message rest ->
YjD x en ->Yb1 x en bs tx msg fence first ->
Yb99 en y parent prev bs tx msg fence first ->
Ycn y bs tx msg fence first[(parent,prev)] ->
YuN start y bs tx msg fence first.
Proof.
intros((B & Per) & All)Next Par(High & _)Pass((A & Cur & _) & Obs & Pres & _) (own & Rt & Single).
pose proof Par as(Cs & _ & _ & _ & Lo & Gap & CAbove & Fr & Room & _).
destruct(Per child rec _ Cs)as((l & _ & (_ & Full & _) & _) & _).
destruct(All child rec _ Cs)as(X & Old & Reg).
split;[exact Next|].
intros p b others(Ep & Rp & Sp1).
destruct B as(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _).
pose proof Cs as(E & R & Chain).
unfold YD in Ec,E,A,Ep;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
assert(O:YdV x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yy)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(Ypi _ _ _ _ _ NP)as(Links & _).
pose proof(Yo4 x y parent prev _ _ SpP Links O)as Sy.
pose proof(Ylb _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists(fun a n=>own a n \/ X a n);split.
- exact(YhY y bs tx msg fence first own X Rt(Pres X(Pass X Old))).
- intros q v[Same|I]base len Rel.
+ destruct(Single q v(or_introl Same)base len Rel);auto.
+ destruct(Ylf _ _ _ _ _ NP q v I)as(Above & Fq).
assert(Hi:YoX x y parent).
{ intros a H;apply O;split;[now right|intro Bad;subst a].
rewrite Yq in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Reg q v(or_intror(or_intror I))base len
(Yj52 x y parent q v Hi Fq Above(Full q v(or_intror I))base len Rel));auto.
Qed.
End QdzA.

Module QdzB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ Qb9 Qpa Qa27 QTz QY Qgw Qia QZ Qap Qf7 QaE Qbp Qxg QTj QeX QjA QN Qbh Qjp QnQ Qae.
Import Qcc Qbiq Q4v Qave QaR QoU Qbis QGm QabQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.


Lemma YlFT(s:S)ev b len d size:
Yef s ev b len ->Yef s ev d size ->b=d /\len=size.
Proof.
intros(t & k & n & o & c & P & K & N0 & O & C & Small & _ & -> & End)
(v & x & y & z & q & V & X & _ & Z & Q & Bound & _ & -> & Last).
rewrite P in V;injection V as <-.
rewrite K in X;injection X as <-.
rewrite O in Z;injection Z as <-.
rewrite C in Q;injection Q as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|lia].
Qed.

Lemma YkJW(s z t:S)child top ev rec tail bs tx msg fence first hp:
YaK s child top((ev,rec)::tail) ->
Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((child,top)::(ev,rec)::tail) ->
Ycp t ev rec ->
Yb1 s t bs tx msg fence first ->
Yb1 z t bs tx msg fence first ->
(forall b len,YcJ t ev b len ->YcJ z ev b len) ->
YaiK s z ev hp bs tx msg fence first ->
Ycn t bs tx msg fence first[(ev,rec)].
Proof.
intros Chain(_ & _ & Saved & _) (X & Rt & Old) (tab & k & n & o & c & size & stride & Sl & Ready & _)Pass Last Back Origin.
destruct(classic(exists b len,Yef t ev b len))as[(b & len & Seg)|None].
2:{ exists X;split;[exact(Pass X Rt)|].
intros p r[E|[]]b len Rel;injection E as <- <-;exfalso;apply None;now exists b,len. }
assert(One:w2n msg+176<=w2n b /\exists owns,YZ t bs tx msg fence first owns /\owns b len).
{ destruct(Origin b len(Back b len(or_introl Seg)))as[[Del|(l & cap & Slot & D & C & Sm & Low & ->)]|(_ & New)].
- destruct(Old ev rec(or_intror(or_introl eq_refl))b len Del)as(O & H).
split;[exact H|exists X;exact(conj(Pass X Rt)O)].
- destruct(Saved top ev ltac:(exists child,top,((ev,rec)::tail);split;[exact Chain|now left]))as((_ & _ & Logs) & _).
destruct(Logs l b cap Slot D C Sm Low)as(H & Y & R & O).
split;[exact H|exists Y;exact(conj(Pass Y R)O)].
- destruct(Pass X Rt)as(h & _ & _ & _ & Ptr & _).
destruct(New(proj1(YdPS t ev tab k n o c size stride Sl Ready h Ptr b len Seg)))as(H & Y & R & O).
split;[exact H|exists Y;exact(conj(Last Y R)O)]. }
destruct One as(H & Y & R & O);exists Y;split;[exact R|].
intros p r[E|[]]d width Rel;injection E as <- <-.
destruct(YlFT t ev b len d width Seg Rel)as[<- <-];auto.
Qed.
End QdzB.

Module Qc3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ QaGf Qax2 Q4v Qgw Qia QoU QZ Qf7 Qcc QaE QbS Qbp Qt3 Qcf QeX QN Qbh Qjp Qad QnQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import QbYy QabQ Qa5K QbeO Qpa QdA QQ QY Qap Qae Qb8 QcO QTj Qkv QeJ Qba6 QaMW Qac Qfq Qh8.


Import QdzA QdzB QTz Qbis Qb9 Qa27 Qxg QaDB.
Lemma YkJR(start s en z t:S)child top ev rec tail bs tx msg fence first hp kind message:
YuN start s bs tx msg fence first ->
Yt4 start t ->
Yq9 s en child top ev rec kind message tail ->YjD s en ->
Yek bs tx msg fence first s ->
w2n msg+176<=scratchStart ->mapped z ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
YHj en z ev rec bs tx msg fence first ->
Yb1 s en bs tx msg fence first ->
YaiK en z ev hp bs tx msg fence first ->
YuN start t bs tx msg fence first.
Proof.
intros Old Next Parent Prot Read Low M End Exit Pass Origin.
pose proof Next as((e & q & rest & rt & st & Post & Nt & Sp & _) & Xt).
pose proof(proj1 Post)as(E & R & _).
destruct(YaJ _ _ _ Nt)as((Fr & Gap & _) & _).
assert(St:Yce t).
{ exists e,q;exact(conj Fr(conj(Ycz t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt & T) & _).
pose proof(proj1(Ybyv en z t ev rec bs tx msg fence first Low M St End Exit))as Fields.
refine(YkM1 start s en t child top ev rec tail kind message bs tx msg fence first Old Next Parent Prot Pass Fields _).
pose proof Fields as(New & Obs & Pres & _).
pose proof New as(A & B & _);unfold YD in A,E.
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(proj1 Parent)as Current.
destruct Old as((_ & Per) & All).
refine(YkJW s z t child top ev rec tail bs tx msg fence first hp Current Read(All child top _ Current)
(proj1(proj1(proj2 T))) (YeA s en t _ _ _ _ _ Pass Pres)_ _ _).
- assert(Id:YHj z z ev rec bs tx msg fence first).
{ refine(conj(proj1 Exit)(conj(proj1(proj2 Exit))(conj _(conj _(conj _ _)))));[intros a W;reflexivity|intros owns Rt;exact Rt|intros;reflexivity|intros;reflexivity]. }
exact(proj1(proj2(proj2(proj1(Ybyv z z t ev rec bs tx msg fence first Low M St End Id))))).
- intros b len Alloc.
refine(proj1(Yc0P z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
+ now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+ assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya0 u ev rec)by(change(Ya0(Yl u)ev rec);now rewrite <-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YboP h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
- intros b len Alloc;destruct(Origin b len Alloc)as[Prev|Fresh];[left|now right].
destruct(Per child top _ Current)as((l & _ & (_ & Tail & _) & _) & _).
refine(Y6a s en ev rec Fr(Tail ev rec(or_introl eq_refl))_ b len Prev).
intros p _ W;exact(proj1 Prot p W).
Qed.
End Qc3b.

Module Qc3c.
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

Import QoW Qb3W QbaZ Qr2 QhR Qtj Qpa QabQ QTz QdA QY Qh8 Qfq Qcz Qoc Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO QJ Qac QN QgS.
Import QiR.
Import QaKh Qa4s Qbir QbpP QaGf Q4v QTj Qad.
Import Qxg Qbis Qb9 Qc3b QOF Qa5K Qf7 QaE Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yj1X(start y z:S):
Yt4 start y ->
(Yl y=Yl z \/
exists(h u:S),mapped h /\Yl h=Yl z /\evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
forall ev rec,YD z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & Bank & Slot) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Obs:YD z e /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,Yax5 e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h & u & M & H & Run & Y)].
- unfold YD;rewrite <-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya0 u e r)by(change(Ya0(Yl u)e r);rewrite <-Y;exact St).
destruct(YboP h u e r M Fr Gap Su Run)as(Ah & Ch & Words).
unfold YD;rewrite <-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae & Cr & Words);unfold YD in Ae,A;rewrite A in Ae;injection Ae as <-;rewrite C in Cr;injection Cr as <-.
exists y,l;auto.
Qed.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yh26(x y:S)j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YuN start x bs tx msg fence first ->
Yt4 start y ->
Yek bs tx msg fence first x ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->Yb1 x en bs tx msg fence first /\exists hp,YaiK en z p hp bs tx msg fence first) ->YuN start y bs tx msg fence first.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->YuN start y bs tx msg fence first).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(View:return_view z p r).
{ refine(Yj1X start y z
Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h & u & H & Catch & U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yl h));rewrite H;exact(YP _ _ _ _ Call Me). }
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)
as(Pass & hp & Back).
exact(YkJR start x en z y child rec p r tail bs tx msg fence first hp kind m Full Next Parent Protection Read
Small(YP _ _ _ _ Call Me)Suffix Exit Pass Back). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc3c.

Module QdzC.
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

Import QbKy QbM Qas Qh8 Qah QeO QfF QatP QbF QaE QaD QQ QcO Qac Qni QN Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Catch.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first lo).

Lemma YiSW(s t:state 64 F):
mapped s ->Yce t ->evaluate(Ywz,s)=(None,t) ->
Frozen s ->Frozen t.
Proof.
intros Ms Stack Run Storage.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(YsT en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s(set_locals(locals s)u)parked D Bt _(fun a L=>Words a ltac:(lia))Storage).
intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.

Lemma YiS5(z t:state 64 F):
mapped z ->Yce t ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
Frozen z ->Frozen t.
Proof.
intros M Pl[E|(h & u & H & Run & U)]Live.
- exact(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z t parked E Live).
- refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked U _).
refine(YiSW h u _ _ Run(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z h parked H Live)).
+ change(mapped(Yl h));now rewrite H.
+ change(Yce(Yl u));now rewrite <-U.
Qed.
End Catch.
End QdzC.

Module QdzD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ Qb9 Qpa Qa27 QTz QY Qgw Qia QZ Qap Qf7 QaE Qbp Qxg QTj QeX QjA QN Qbh Qjp QnQ Qae.
Import QbS Qax2 QoU QatP Qas Qcc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma Yj5T {F}(s t:state 64 F)ev parent previous:
YoX s t ev ->YG parent ->w2n ev+280<=w2n previous ->
Ycp s parent previous ->
forall b len,YcJ s parent b len ->YcJ t parent b len.
Proof.
intros Hi(_ & Roof & _)Gap(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yj t p i=Yj s p i).
{ intros p i H Bound;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' & c & P & Data & Cap & Small & Heap & ->)].
- left;apply(YAS t s parent tab b len);[rewrite High by lia;exact Tab|symmetry;apply(High parent 136);lia| |exact T].
intros i Ii;symmetry;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite L in P;injection P as <-.
right;exists l,c;rewrite(High parent 88 ltac:(lia)ltac:(lia)), (High l 0 ltac:(lia)ltac:(lia)), (High l 16 ltac:(lia)ltac:(lia)).
auto 8.
Qed.

Lemma YlFu(start en y:S)parent prev tail bs pl rows n bo arr tx log buf address msg fence first lo:
Yt4 start y ->YaK y parent prev tail ->
YdV en y parent prev ->
(forall p r,List.In(p,r)tail ->
packet_live en y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->
YYQ y tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((ev & rec & rest & root & stack & ((A & C & _) & _) & N & Sp & _) & All)Ch Obs Frozen.
destruct(All parent prev tail Ch)as((l & _ & (_ & Tl & _) & _) & _).
destruct Ch as(E & R & Chain).
unfold YD in E,A;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst rest.
assert(Hi:YoX y en parent).
{ intros a H;symmetry;apply Obs;split;[now right|intro Bad;subst a].
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros p r I.
destruct(Frozen p r I)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
intros h q P Q Reg b len d k Alloc.
exact(Apart h q P Q Reg b len d k(Yj5T y en parent p r Hi Fr Above(Tl p r I)b len Alloc)).
Qed.
End QdzD.

Module QdzE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QzZ Qb9 Qpa Qa27 QTz QY Qgw Qia QZ Qap Qf7 QaE Qbp Qxg QTj QeX QjA QN Qbh Qjp QnQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import QdzC QdzD QabQ Qa5K QbS QQ QcO Qb8 Qfq Qh8 Qcf Qac QoU QatP Qas Qax2 Qcc QaD.

Lemma YkNq(start x en z y:S)child rec parent prev rest kind message bs pl rows n bo arr tx log buf address msg fence first lo:
Yt4 start x ->Yt4 start y ->
Yq9 x en child rec parent prev kind message rest ->
YjD x en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n msg+176<=scratchStart ->mapped z ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->
YHj en z parent prev bs tx msg fence first ->
(forall q v,List.In(q,v)rest ->
packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->
forall p b others,YaK y p b others ->
YYQ y others bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(B & Per)Next Par(High & _)Before After Low M End Exit Frozen.
pose proof Next as((e & q & older & rt & st & Post & Nt & _) & _).
destruct(YaJ _ _ _ Nt)as((F & Space & _) & _).
assert(St:Yce y).
{ exists e,q;exact(conj F(conj(Ycz y e q Post)(conj Space(proj1 Post)))). }
pose proof(proj1(Ybyv en z y parent prev bs tx msg fence first Low M St End Exit))as((A & Cur & _) & Obs & _).
clear e q older rt st Post Nt F Space.
pose proof Par as(Cs & _ & _ & _ & Lo & Gap & CAbove & Fr & Room & _).
intros p b others(Ep & Rp & Sp1).
destruct B as(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _).
pose proof Cs as(E & R & Chain).
unfold YD in Ec,E,A,Ep;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(Ylb _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
assert(O:YdV x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yy)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(Ypi _ _ _ _ _ NP)as(Links & _).
pose proof(Yo4 x y parent prev _ _ SpP Links O)as Sy.
pose proof(Ylb _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
refine(YlFu start en y parent prev _ bs pl rows n bo arr tx log buf address msg fence first lo Next(conj A(conj Cur Sy))Obs _).
intros f v I.
exact(YiS5 bs pl rows n bo arr tx log buf address msg fence first lo Before After en f z y M St End(Frozen f v I)).
Qed.
End QdzE.

Module QdzF.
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

Import QoW Qb3W QbaZ Qr2 QhR Qtj Qpa QabQ QTz QdA QY Qh8 Qfq Qcz Qoc Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO QJ Qac QN QgS.
Import QiR.
Import QaKh Qa4s Qbir QbpP QaGf Q4v QTj Qad.
Import Qxg Qbis Qb9 Qc3b QOF Qa5K Qf7 QaE Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QdzE Qax2 QoU QatP Qas Qcc Qbh QnQ.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Local Abbreviation Tails:=(fun y:S=>forall e c older,YaK y e c older ->
YYQ y older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem Yh3c(x y:S)j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YuN start x bs tx msg fence first ->
Yt4 start y ->
Yek bs tx msg fence first x ->
Ya4h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(forall q v,List.In(q,v)tail ->
packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) \/ Tails y) ->Tails y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(Yl y=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl y=Yl u) ->Tails y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as[Keep|Direct];[|exact Direct].
exact(YkNq start x en z y child rec p r tail kind m bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
(proj1 Full)Next Parent Protection Before After Small(YP _ _ _ _ Call Me)Suffix Exit Keep). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End QdzF.

Module Qcve.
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
Import Qam0 Qcbp QbKy Q8i QadU Qa5v Qas QY Qyl Qa2 Q6d QBk QuS QatP QZ Qap QaE Qm4 QaD Qbr QQ QwA Qqk Qcf QN QBl Qai0 QRe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ye0X(origin s t:S)parked p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow Init.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
destruct(Ye09 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbD k _(Ybw k 8)(Yyo p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked D B K Keep _).
exact(Yf15 bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s u parked hp top Step
(fun k I=>Saved k(or_intror I))Init).
Qed.

Theorem Yiil(origin s t:S)parked ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Init.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbD k _(Ybw k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked
(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx)) (eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K _ Init).
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
End Qcve.

Module QcJE.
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

Import QbKy Qa5v Qas Qa2 QBk QuS QatP QZ Qap QbV Qbw QaE QaD QQ QgR QJ QN QQ9 QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Suffix.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address
(Qas.BuilderKeyBuffer buf)msg fence first lo).

Lemma YkBy(a c:state 64 F)parent:
YG parent ->mapped a ->YD a parent ->evaluate(Ynh,a)=(None,c) ->
Frozen a ->Frozen c.
Proof.
intros Fr M A Account Live.
pose proof(Y5v a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After origin a c parked D B(fun k _=>Keys k)_ Live).
intros p Bound;apply(YKC a c parent None(proj1 M)A Account).
intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia].
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgRU(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->evaluate(YiF,s)=(r,t) ->Frozen s ->Frozen t.
Proof.
intros M Fe Ev Run Gi.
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
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked Dom Be Keys _ Gi).
intros;apply HK;lia.
Qed.

Lemma Yh9R(x s:state 64 F) (ev rec:word 64):
mapped x ->w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->Frozen x ->Frozen s.
Proof.
intros Mx Gap Range Copy Gi.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
refine(YbrW bs pl rows n bo arr tx log buf address msg fence first lo Before After origin x s parked Dx Bx _ _ Gi).
- intros k I;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;apply K;now left.
Qed.
End Suffix.
End QcJE.
