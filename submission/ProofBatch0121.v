From Candidate Require Import ProofBatch0083 ProofBatch0090 ProofBatch0086 ProofBatch0092 ProofBatch0009 ProofBatch0000 ProofBatch0067 ProofBatch0081 ProofBatch0058 ProofBatch0016 ProofBatch0004 ProofBatch0054 ProofBatch0036 ProofBatch0066 ProofBatch0007 ProofBatch0014 ProofBatch0005 ProofBatch0034 ProofBatch0077 ProofBatch0015 ProofBatch0027 ProofBatch0062 ProofBatch0013 ProofBatch0057 ProofBatch0023 ProofBatch0056 ProofBatch0003 ProofBatch0041 ProofBatch0091 ProofBatch0120 ProofBatch0035 ProofBatch0084 ProofBatch0082 ProofBatch0085 ProofBatch0097 ProofBatch0095 ProofBatch0018 ProofBatch0001 ProofBatch0046 ProofBatch0073 ProofBatch0043 ProofBatch0047 ProofBatch0052 ProofBatch0094 ProofBatch0089 ProofBatch0080 ProofBatch0019 ProofBatch0006 ProofBatch0022 ProofBatch0042 ProofBatch0088 ProofBatch0026 ProofBatch0096 ProofBatch0107 ProofBatch0105 ProofBatch0102 ProofBatch0100 ProofBatch0099 ProofBatch0060 ProofBatch0024 ProofBatch0055 ProofBatch0059 ProofBatch0098 ProofBatch0012 ProofBatch0037 ProofBatch0045 ProofBatch0070 ProofBatch0051 ProofBatch0071 ProofBatch0069 ProofBatch0074 ProofBatch0011 ProofBatch0049 ProofBatch0044 ProofBatch0053 ProofBatch0038 ProofBatch0039 ProofBatch0028 ProofBatch0030 ProofBatch0063 ProofBatch0116 ProofBatch0020 ProofBatch0111 ProofBatch0112 ProofBatch0119 ProofBatch0076 ProofBatch0079 ProofBatch0103 ProofBatch0072 ProofBatch0075 ProofBatch0033 ProofBatch0068 ProofBatch0008 ProofBatch0065 ProofBatch0117 ProofBatch0118 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QaG5.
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

Import QuN QaEH QaYN Qxu QLx QVS QY QT QU Qjf Qfq QeJ Qga QaK QZ Qap QaE QbQ QaV Qbr Q19 Qaco Qab4 QQ QbS Qbp Qa1T QJ Qbv Qac Qag QaS QiU Qaa QN QG QgS Qet Qaw.
Import Qbwz QbS0 Qatc Qad Qae.
Import QbXT QaxW Qcf QeO Qel QhH QaH Qay Qb8.
Import QaR QaMW QcK QbA Qavd BBCopy QaSH.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YbSp {F}(start a out:state 64 F)ev rec l op(hp:word 64) (Q:word 64->Prop):
YFi a ev l hp Q ->
mapped start ->reached QG.entry_call start Yz a ->
160<=op<=164 ->eval a Yan=Some(ValWord(n2w op)) ->mapped a ->YG ev ->w2n rec+104<=w2n ev ->
Yaw a ev rec ->YK4(Yl a)ev rec l ->
Yab a ev ->Y7 a ->YdU a ->evaluate(Yz,a)=(None,out) ->
YaPe a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(Yub a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32 & G64 & Gas & AlignLen & _).
assert(Al:Ydp a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=Y8(memory a)ev 64)in *.
set(height:=Y8(memory a)ev 16).
assert(H16:Yj a ev 16=Word height)by apply Ybo.

pose proof Storage as(data & count & cap & H & Hi & _ & _ & _ & _ & _ & _ & Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YaPe a(Yl z)ev rec hp Q).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=YaY a(n2w op)).
pose proof(Yis _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YbgV en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yei a en ev rec MG St)as Sen.
assert(W:YK4 en ev rec l)by(change(YK4(Yl en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev & _) & _).
assert(Bfen:Yab en ev)by exact(Yej a en ev MG Bf).
assert(Baen:Y7 en)by(unfold Y7,YaL in *;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in *;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in *;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y1p en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(Ymo a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yo en hp)by(unfold Yo;rewrite G;exact H).
pose proof(YeGM start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaU o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YbAR|]. change(YFi(Yl en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz & _) & _ & Arena & _) & B & T & Keep & Slots & stop & Le & _ & _ & _ & _ & Hs & Lim & _).
destruct Arena as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Align & _).
unfold Yo in Hs;rewrite Hh in Hs;injection Hs as <-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yj in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(YaQ YI Yz a)as(kk & W).
destruct(YgY a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Mz:mapped z)by exact(YP _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yg9 u out exn(proj1 Mz)Er Handler)as(err & ls & v & rv & -> & Arg & Body & End).
set(entry:=set_locals ls(dec_clock u))in *.
assert(Pre:YaPe a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev & Cur & Empty & _) & B & T & Keep & Slots & stop & Hs & Align & Bounds).
destruct(Ynl entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys & Words).
pose proof(Ycz a ev rec St)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(YdDP start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+ intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+ split.
* intros i I;rewrite<-(Slots i I);unfold Yj;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
* exists stop;split;[unfold Yo;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.

 
Definition YeG5 {F}(a:state 64 F)ev(msg:word 64):=
forall l data,Yj a ev 88=panSem.Word l ->Yj a l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+40<=w2n data.

Lemma YjxW {F}(start a out:state 64 F)ev rec l op bs tx msg fence first owns:
mapped start ->reached QG.entry_call start Yz a ->
160<=op<=164 ->eval a Yan=Some(ValWord(n2w op)) ->mapped a ->YG ev ->w2n rec+104<=w2n ev ->
Yaw a ev rec ->YK4(Yl a)ev rec l ->
Yab a ev ->Y7 a ->YdU a ->evaluate(Yz,a)=(None,out) ->
YZ a bs tx msg fence first owns ->
Yj out ev 112=Yj a ev 112 /\
(YeG5 a ev msg ->Yj out msg 32=Yj a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call
(hp & old & fresh & warm & H & _ & Max & _ & _ & _ & Size & Room & _).
change(w2n Yy)with scratchStart in Max.
assert(Storage:YFi a ev l hp(fun c=>YeG5 a ev msg /\c=(msg+n2w 32)%w)).
{ change(YK4 a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n & cap & Slot & Vec & Low & High & Pos & Fit & End & _) & _ & Ptr).
rewrite Ptr in Slot;injection Slot as <-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c(Floor & ->);rewrite Yq by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr(proj1 Vec)Heap);lia. }
destruct(YbSp start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)
as(_ & _ & _ & Keep & Slots & _).
exact(conj(Slots 112(or_introl eq_refl))(fun Floor=>Keep _(conj Floor eq_refl))).
Qed.
End QaG5.

Module QaLr.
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
Import QaEH QY Qf7 QoU QauL QaG5 QjA Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma Yc0S {F}(x s:state 64 F)ev msg rec l:
memory s=memory x ->YdQe x ev msg ->YK4(Yl s)ev rec l ->
YeG5 s ev msg.
Proof.
intros E Floor((_ & Log) & _)p d Slot Ptr Low.
pose proof(YdKy x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.

Lemma Yj1e {F}(x s:state 64 F)ev msg rec:
memory s=memory x ->YdQe x ev msg ->Ycp s ev rec ->
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,Yef s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor(tab & keys & nodes & ord & cap & size & stride & _ & _ & _ & Owned & _).
split;[exact(YdKy x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold Yef,Yj in R;now rewrite E in R.
Qed.
End QaLr.

Module Qck9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qj2 Qaju Qon Qau Qel Qjf Qfq Qb8 QaK Qap QaE QbQ QhE Qajw Qrs Qqd QQ Qajv Qru QVa QSC QoI QEB QdS Qajg QjM QJ QN QG Qk5 QmK QoT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma YeOX input ctxt s0 k a u v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
Yl4 a v ->eval a Yan=Some(ValWord(n2w v)) ->
evaluate(Yz,a)=(None,u) ->mapped a ->Y7 a ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
Ydo a u ev rec /\Yab u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(Ycz a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(YdCe input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena
(YQB start a M(Yad guestAst _ s0 D)Site)Body).
- destruct(Yub a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(Ybc0 input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(Ybc0 input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(Yc3G input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+ exact(YcXI input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YaIB a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YdGZ a u Ma Arena Fetch Body
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p & r & _ & _ & (A & _) & Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YD in Act,A;rewrite Act in A;injection A as <-;exact Out.
- exact(YdJE input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(YaTS a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(Ycb5 true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+ exact(Ycb5 false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.

Lemma YeOY input ctxt s0 k a u v ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
Yl4 a v ->eval a Yan=Some(ValWord(n2w v)) ->
evaluate(Yz,a)=(None,u) ->mapped a ->Y7 a ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
placeP a ev rec l ->
placeP u ev rec l /\
forall x,Yls ev rec x ->Yen ev rec x ->w2n rec<=w2n x ->
x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x) ->
cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(Ycz a ev rec L)as Lo.
pose proof(YQB start a M(Yad guestAst _ s0 D)Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- split;[exact(YgeS input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(Ycqt input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Yub a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ split;[exact(YejE input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(Ybc1 input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(YejE input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(Ybc1 input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ split;[exact(YgK1 input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(Ycxj input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ split;[exact(YgnZ input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(Ycsq input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(YgpV a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(Yb3V a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(YgwQ input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(Yb5i input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(YaTS a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ split;[exact(Yhpo a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YcFv a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ split;[exact(Yfyn a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(Ychc a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End Qck9.

Module QaGh.
Import QqV.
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
Import QK1 QQB Qata QGu QuN QaWa QaDB QjJ Q1l QL4 Qah Qel Qgw Qfq QeJ QaK QZ Qf7 Qcc Qaj Qba Qnz Qawa QuH QGB QhE QQ QbS Qbp QqM Qt3 Qjz QJ Q3O QGU QjA QaR QN Qaq QG Qk5 Qaz Qby QeY Qad QQQ Qahp Qae.
Import QoI QSC QbQ Qaw.
Import Qck9 Qj2 Qan QjM QdS Qau Qqd.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst dispatcher.

 
Theorem YeOQ input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->(((YjQ byte \/w2n byte=64) \/w2n byte=92) \/Yl4 a(w2n byte)) ->w2n YF<=w2n bs ->
(Yl4 a(w2n byte) ->Yab a ev) ->Y7 a ->
eval a Yan=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
YaK a ev rec tail ->YZ a bs tx msg fence first owns ->
evaluate(Yz,a)=(None,out) ->YrE a msg ->Y8l a PropertyOfSegment ->
(forall x,YdW a ev x ->memory out x=memory a x) /\
xinv ev rec tail l out /\ YdV a out ev rec /\ Y8l out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_ & Ps & _).
pose proof Live as(Sx & (Act & Tl & _) & Pl & L88).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(Ycz a ev rec Sx)as Low.
destruct(Y3B input ctxt s0 k a D Site)as(bsg & ws & B & W & Fit).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
change(w2n Yy)with scratchStart in Hi.

assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Obs:YdV a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(YeOX input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:YYo(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(Yaj9 byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(YRA input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a Yan=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(Yapw input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l /\
FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\
(forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\
(forall x,Yls ev rec x ->Yen ev rec x ->scratchStart<=w2n x ->
w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w ->
(forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(YeOY input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap(conj Sx(conj Pl L88)))as(Placed & Protect).
pose proof(YQB start a Ms(Yad guestAst _ s0 D)Site)as Rdy.
destruct(Yadz input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx(Buf LoadOp)Fetch Fe Low Gap Hp Hi Call)as(_ & Keys & Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a Yan=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(YJf input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1 & Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
split;[exact(Yd2a input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(Y4B input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia)ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(YbAc input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(Yaj9 byte Ar))as Check.
split;[exact(Ydh9 input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(Yauz input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(Ybbs input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)Cell Call).
- assert(Check:YaiF(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(YdhU start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(Ybbm start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+ intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+ intros x Cls Hd Sa _ _ _ _ Cell;exact(YaTf start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia)Cell Call). }
destruct Effects as((Wo & Plo & L88o) & Heap & Wint & High).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Ytw a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yef a p b len ->forall x,YA b len x ->
w2n msg+176<=w2n x /\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len(or_introl Rs))as Mb.
assert(Pp:YAO a p r)by(destruct I as[E|I];[injection E as <- <-;exact(Yev a ev rec Act)|exact(Yev a p r(Tl p r I))]).
destruct(YF1 a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
unfold YA in Cw;split;lia. }
assert(Keep:forall x,YdW a ev x ->memory out x=memory a x).
{ intros x A.
destruct(YxU a ev rec hp x(Yev a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(YIC a ev rec hp x(Yev a ev rec Act)Fe Hp A Hlow)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2). }
pose proof(YP4 a ev rec base(w2n cap)hp(Yev a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(Yae4 ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YO9 ->Ylg(w2n ev+i)8 x).
{ intros i I;unfold Ylg;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(YdI5 a out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs
(YcHs a out ev rec(proj1 Chain) (proj1(proj1 Wo))Fe Act(fun x A _=>Keep x A))_).
intros b0 len0 Alloc.
refine(Y6a a out ev rec Fe Act(fun a A _=>Keep a A)b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(YQP a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Theorem YdKs input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->(((YjQ byte \/w2n byte=64) \/w2n byte=92) \/Yl4 a(w2n byte)) ->w2n YF<=w2n bs ->
Yab a ev ->Y7 a ->
eval a Yan=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
YaK a ev rec tail ->YZ a bs tx msg fence first owns ->
evaluate(Yz,a)=(None,out) ->YrE a msg ->Y8l a PropertyOfSegment ->
xinv ev rec tail l out /\ YdV a out ev rec /\ Y8l out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(YeOQ input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment
D Site Cases Front(fun _=>Buf)Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End QaGh.

Module QaKN.
Import QqV.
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
Import Qata Qkh Qj2 Qau Qfq Qb8 Qan QaK Qap QbQ Qaj Qqd QQ QcO QJ QaR QdO QN Qaa QG Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Yc0W input ctxt s0 k a out ev rec(op:word 8)bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
(Yer a op \/Yl4 a(w2n op)) ->
w2n YF<=w2n bs ->Yab a ev ->Y7 a ->
eval a Yan=Some(ValWord(w2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->
YZ a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(Yz,a)=(None,out) ->YeG a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
pose proof(Ycz a ev rec X)as Low.
assert(Effect:(forall key,List.In key Ylu ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(YEK a out ev rec hp op Price Fetch M Fe Low Gap(proj1 X)Hp Max Run)
as(_ & Keys & Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yadz input ctxt s0 k a out(w2n op)ev rec hp D Site Mem
(YQB start a Ms(Yad guestAst _ s0 D)Site)
M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_ & Keys & Write).
split;[exact Keys|intros p L End;exact(Write p(N.le_trans _ _ _ Front L)End)]. }
destruct Effect as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
intros extra T;exists extra;split;[|auto].
refine(YbTX a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix(N.le_refl _)_ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-;exact Keep.
Qed.

Import QjJ Qcc QbS Q3O Qmz QaGh QGU QeJ.

Lemma Yj1A input ctxt s0 k a out root stack ev rec tail l(op:word 8)bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
((YjQ op \/w2n op=64 \/w2n op=92) \/Yer a op \/Yl4 a(w2n op)) ->
w2n YF<=w2n bs ->Yab a ev ->Y7 a ->
eval a Yan=Some(ValWord(w2w op)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaK a ev rec tail ->
YZ a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
evaluate(Yz,a)=(None,out) ->YrE a msg ->
Yrv a bs tx msg fence first ->YtQ a ->
((YjQ op \/w2n op=64 \/w2n op=92) ->YeG a out bs tx msg fence first) ->
Yrv out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(YeOZ a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
exact(Yc0W input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other
Front Buf Arena Fetch M Fe Gap(proj1 X)Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+ refine(proj1(proj2(proj2(YdKs input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site _ Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order)))));tauto.
+ pose proof Rt as(hp & os & fs & ws & Hp & _ & Max & _).
exact(proj1(proj2(proj2(YcuJ input ctxt s0 k a out root stack ev rec tail op hp l Q
D Site Price Fetch M N X Hp Max C Run(conj Prev Order))))).
+ exact(proj1(proj2(proj2(YdKs input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q
D Site(or_intror Mem)Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order))))).
Qed.
End QaKN.

Module QV4.
Import QY.
Import QqV.
Import QiT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qku QjJ Qb9 Qau Qgw Qk7 Qia QeJ QoU QaK QZ Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab Qkv Qxg Qai QcL QaH Q96 QcO Qq5 Qe6 Qfg Qeo Qor QJ Qac Qag QiS QaGh Q3O QauL QGU Qaa QaR QN QpU QG Qay Qbh QyZ.
Import QdA QbQ.
Import Qj2 Qan.
Import Qho BBCopy QmK.
Import Qmz QaKN Qkh.
Import Qo3 BBPc QiT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yc00(s t:S)Q:
Yl t=Yl s ->YLx s Q ->YLx t Q.
Proof.
intros Frame Old ev rec tail(E & R & Ch)p r I b len Item.
rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
pose proof(Yim t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch)as Chain.
apply(Old ev rec tail(conj E(conj R Chain))p r I b len).
change(YcJ(Yl s)p b len);rewrite <-Frame;exact Item.
Qed.

Lemma YxI(s t:S)msg:
Yl t=Yl s ->YrE s msg ->YrE t msg.
Proof. exact(Yc00 s t(Yaup msg)). Qed.

Lemma Yz0(s t:S)bs tx msg fence first:
Yl t=Yl s ->Yrv s bs tx msg fence first ->Yrv t bs tx msg fence first.
Proof.
intros Same(owns & R & All);exists owns.
exact(conj(Ya1 s t bs tx msg fence first Same owns R)
(Yc00 s t owns Same All)).
Qed.

Definition Ybh3(start:S)bs tx msg fence first(Live:S->Prop):=
forall x a u(op:word 8),Live x ->(YjQ op \/w2n op=64 \/w2n op=92) ->
Yl a=Yl x ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->
YeG a u bs tx msg fence first.

Theorem YdKI {F}(start s t:state 64 F)ev rec tail l:
Yt4 start s ->YaK s ev rec tail ->clock t<=clock s ->
YdV s t ev rec ->xinv ev rec tail l t ->
Yt4 start t.
Proof.
intros(B & X)Cs Time Obs Xt.
pose proof B as(ev0 & rec0 & tail0 & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof Cs as(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold YD in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(Ylb s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_ & Pk).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YTB start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp & La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YaP2 s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0 & Xs) & _).
pose proof Xs as(_ &(_ & Tl & _) & _).
pose proof(YbvQ s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St & _).
pose proof(proj1 St)as(Et & Crt & _).
assert(Ct':YaK t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' & R' & C').
unfold YD in Et;rewrite Et in E';injection E' as <-;rewrite Crt in R';injection R' as <-.
pose proof(Ylb t ev rec _ Sp _ C')as Eq2;injection Eq2 as <-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.

Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F)bs tx msg fence first x:=
Live x /\Yt4 start x /\YrE x msg /\Yrv x bs tx msg fence first /\YtQ x.

Lemma Yc0Q {F}(Live:state 64 F->Prop)start bs tx msg fence first head x:
live_history(packet_live Live start bs tx msg fence first)head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run(proj1 La) (fun On'=>proj1(Lb On'))).
Qed.

Definition YeXF {F}(head:state 64 F)lower(Live:state 64 F->Prop):=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
lower<=clock x ->live_history Live head x ->
forall a(op:word 8),Yl a=Yl x ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
List.In(w2n op)Yaa5 ->YdU a /\forall ev,YD a ev ->YJA(memory a)ev=true.

Lemma YbLD {F}(a:state 64 F)(op:word 8):
~(((YjQ op \/w2n op=64) \/w2n op=92) \/Yl4 a(w2n op)) ->
~Yer a op ->
(List.In(w2n op)Yaa5 ->YdU a /\forall ev,YD a ev ->YJA(memory a)ev=true) ->
List.In(w2n op)Yfi.
Proof.
intros Ex P Ranges.
assert(N:~YjQ op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~Yl4 a(w2n op))by(intro H;apply Ex;now right).
destruct(Yabd a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C & St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold Yaa5 in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Definition YdQf {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work YI YU(dec_clock x)=Some j ->
Aux x ->YbL start x ->Yt4 start x ->YrE x msg ->Yrv x bs tx msg fence first ->YtQ x ->
(YbM(dec_clock x)y j ->Yj y msg 32=Yj x msg 32 /\Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->~(((YjQ op \/w2n op=64) \/w2n op=92) \/Yl4 a(w2n op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
reached driver head Yz a ->lower<=clock u ->
~YbM(dec_clock x)y j ->y=Yjq(dec_clock x)u pc ->
~Yer a op ->List.In(w2n op)Yfi ->Yt4 start y /\YrE y msg /\Yrv y bs tx msg fence first /\YtQ y).
End QV4.

Module QaKk.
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
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qaj Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yav9 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yjs s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->
caller_path emit_mark YafN mid opcode h ->
forall b len,Yef s ev b len ->forall p,YA b len p ->
memory mid p=memory s p) ->
forall h site args x,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
Yf4 x /\YaUI s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YazO h x site args(fun u=>Yf4 u /\YaUI s u ev tx msg)Mh
_ _ _ At Here).
- intros u v Data Dom Be(Range & Pre).
split;[apply(Yatx u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(Ydri s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YIK input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top & _ & _ & _ & Hp & Al & Max & BT' & TF' & FM' & MF' & FH' & _).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YcNW s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' & len & Seg & Word)].
+ exact(proj2(proj2(Prefix p Watch))).
+ exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_ & Pre).
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv Trail Name))as Prefix.
pose proof(YE1 s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YbOk s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YcNX input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.

Theorem Yi9B input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yjs s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yab h ev ->Yab t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(YcOj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(Ybmm input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yav9 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbD _ _(Ybw(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yj t ev off=Yj h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(YbXP h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yab,Y8;unfold Yj in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.

Theorem Yi9C input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yjs s bs tx msg fence first ev ->
Yab s ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
rj_inv s ev rec tail l bs tx msg fence first x ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv s ev rec tail l bs tx msg fence first z) ->
forall t,evaluate(Yz,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(YfO8 main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaN _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(Yi9B input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(Yab(Yl h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YfO9 h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YfPr input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[QaMm.YdrW map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YfNR s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.

Theorem Yf9m input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yjs s bs tx msg fence first ev ->
Yab s ev ->
YSa s ev tail ->
forall t,evaluate(Yz,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(Yi9C input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.
pose proof(YdPz input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YE1 s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yac _ _ _ _ At))as Mx.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
exact(YfSO input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v
D Map(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))N
(Yi0 x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)
(YfSQ s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X))
(Yi0 x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart
(Ypv s x y _ _ _ _ _ Rel(Yu6 x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End QaKk.

Module Qk4.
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
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qaj Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3 QG.
Import SourceSemantics.
Import QaKk QuH Qaup Qj9 Qjf Qaj QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition Yvt(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s /\
Ycx bs tx msg fence first s ev /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Yjs s bs tx msg fence first ev /\YSa s ev tail.

Theorem Ycre input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yvt s ev rec ->Yab s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart)Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yf9m input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X & _) & _ & Obs) & Bt).
exact(conj(conj X Obs)Bt).
Qed.
End Qk4.

Module QaB1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QXl Qax QQ Qamd Qao QJ QkZ QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Import Qab QU QH1 ReachKey QWx QjR Qpd QK6 Qau1 QsK Qag Qac Qap Qae Qaa Qaf.
End QaB1.

Module QaB2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qag QaB1 Qan0 QayT.
Lemma YfNf(g x:S)val ev:
mapped g ->Yabg g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->
reached YRL g delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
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

destruct(YcW g x None _ _ Run)as(b & ls & sh & ret & u & _ & _ & _ & Loc).
exists key;unfold Ya;rewrite Loc;exact Word.
Qed.

Lemma Yioi op(mid x:S)val ev:
(op=244 \/op=250) ->mapped mid ->Yabg mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(Yagz op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(YfNf g x val ev M(YTC mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply YaS.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>pose proof(YP _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Yako _ _ _ _(proj1(proj2(YauH op Op)))Mu R eq_refl)as(Bad & _).
destruct Op as[->| ->];discriminate Bad.
Qed.
End QaB2.

Module QblU.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.
Local Abbreviation gc:=(Yh guestFn_get_code).

Lemma YfE6 {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(gc,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(YbD k _(Ybw k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.





Theorem Yh5B {F}(s t o:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(gc,s)=(Some(panSem.Return ret),t) ->
YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap(Banks & Buffer).
destruct(YeK s ev rec(proj1 Banks))as(sp & _ & L & H).
refine(YBb o s t ev rec Fe Gap(YfE6 s t _(proj1 M)Run)_ Banks Buffer).
intros a A;apply(Ya8Z s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.

Lemma YiVk:YpF gc.
Proof. unfold YpF,Yagw;intros k I;cbn[YHv map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YiVj:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End QblU.

Module QvG.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qhk Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qaw7 QUA QbF1 Qag.
Lemma Yfh {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
YdG y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(Yh2 x y _ _ _ _ _ _ _ _ _ _ _ _ H(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.

Theorem YcWB input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YdG ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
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

pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfh ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm & Cache & Idx).
pose proof(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl
(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(Yfh z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yfh last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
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
pose proof(Yfh u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2 & C2 & I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

destruct(YdUb en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz & Cz).
pose proof(YgZY en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(Yfh last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
apply(Yfh u2 last2 _ _ _ _ _ _ _ _ _ _ _ _(Yjk _ _ _ _ Tail2)).
exact(Yfh z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Rz(conj Cz Iz))).
Qed.
End QvG.

Module Qadp.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qhk Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.

Import QY QZ.
Theorem Yago input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef /\Yj ef ev 112=Yj ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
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
pose proof(YgC o ex en ev rec eq_refl Ix)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(exact(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(YbZQ input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(YaSV input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(YgC o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:Yj z ev 112=Yj ex ev 112).
{ exact(Y1a input ctxt s0 k en z v1(ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen target Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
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
pose proof(YgC o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(Yh5B en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)
Me2 Sk Body2 Fe Gap Ien2)as Iz2.

lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
split.
2:{ unfold Yj;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2),
(f_equal memory(Yjk _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(Ya8Z en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2(ev+n2w 112)%w ltac:(change(w2n Yy)with scratchStart;lia))Ptr). }
apply(YgC o last1 ef ev rec Ft1).
apply(YgC o last2 last1 ev rec Ft2).
exact(YgC o u2 last2 ev rec(Yjk _ _ _ _ Tail2)(YgC o z2 u2 ev rec eq_refl Iz2)).
Qed.

Theorem Yb2z input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(Yago input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End Qadp.

Module Qag0.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qhk Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qadp QaaU QpV Qbo Qad QGP Qm7 Qpp QaV Qag.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YbF1:YpF ec.
Proof. unfold YpF,Yagw;intros k I;cbn[YHv map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YbF0:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaQr {F}:@YCz F Yiu.
Proof.
apply(Yzt Yos(@Yhw F)).
vm_compute;reflexivity.
Qed.

Lemma YcnA {F}(x y o:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap(hp & stop & HF & G & Hi) (Banks & Buffer & fp0 & fp & sp & (Hp & Fp & Sp) & L & H & A & B & C & Al & Af & As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as <-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(YeK x ev rec(proj1 Banks))as(ptr & _ & Lo & Hr).
destruct(YBb o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W & Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n Yy)with scratchStart in Span.
unfold YbK;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.

Import QY QZ.
Theorem Ygiq input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yiu)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yiu,ex)=(Some(panSem.Return v),ef) ->
rjbL o ev rec ef /\Yj ef ev 112=Yj ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y /\Yj y ev 112=Yj ex ev 112).
refine(YZ4 ex ef v Q Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _).
- intros x y E _ _(H & Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold Yj;rewrite(f_equal(@fst _ _)E:memory y=memory x);exact Slot.
- intros x y Fresh(H & Slot);split;[exact(YcnA x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_ & _ & _ & _ & Hi).
rewrite <-Slot;unfold Yj;apply Hi.
pose proof Fe as(Base & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached Yiu ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yago input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(YoF o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdD ex en _ _ eq_refl Idx)Order eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W & Buf) & Slot).
split;[|exact Slot].
exact(conj W(conj Buf(Yae7 input ctxt s0 k lower en z ec _ D U P Re YbF1 YbF0 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Qag0.

Module QWa.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qhk Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qadp QaaU QpV Qbo Qad QGP Qm7 Qpp QaV Qag.

Import Qag0 Qbv QaK Qbu Qao.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition YaT2(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n YF<=w2n bs /\Yah bs tx /\
Yak en bs pl rows n bo arr tx log builder msg fence first /\
YbS en bs tx /\Ya en(strlit "addr")target /\YdQ en bs tx target.

Import QY.
Definition Ya5M(o:S)ev rec(x:S):=rjbL o ev rec x /\Yj x ev 112=Yj o ev 112.
Lemma YeFl input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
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
Yaf r ->rjbL o ev rec z /\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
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
+ destruct(Yago input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz & Pz) & Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(Yae7 input ctxt s0 k lower en z ec _ D U P Re YbF1 YbF0 Body Logic.I Lz(proj2(proj2 Ien))))).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(Ygiq input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q & Slot).
exact(conj Q Slot).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YaQr en z ex C Body).
Qed.

Lemma YeFk input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
YaT2(set_locals ls(dec_clock x))) ->
YcC(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(YeFl input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QWa.

Module QaB3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics.
Import extra.

Lemma YcWD input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yiu s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->w2n YF<=w2n bs ->
let P:=fun u=>YdG u bs pl rows n bo arr tx log builder msg fence first in
P s ->Yah bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->P t /\YasA t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(YgGz s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in * end.
assert(Reach:reached Yiu s(Yh guestFn_ext_code_of)u).
{ change Yiu with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }

pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(YcWB input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D
(Yn _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor
(Yh2 s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End QaB3.

Module QWe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics.
Import extra.


Import QaG QWa QaB3.

Definition YN4(en:S)bs pl rows n bo arr tx log builder msg fence first:=
exists key,w2n YF<=w2n bs /\Yah bs tx /\
YdG en bs pl rows n bo arr tx log builder msg fence first /\
Ya en(strlit "addr")key /\YdQ en bs tx key.

Lemma YfZO en bs pl rows n bo arr tx log builder msg fence first:
YN4 en bs pl rows n bo arr tx log builder msg fence first ->YaT2 en.
Proof.
intros(key & Low & Order & (R & _ & I) & Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.

Lemma YbGZ(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n YF<=w2n bs ->Yah bs tx ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
Ya x name key ->YdQ x bs tx key ->
QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key(vs & Args & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _(conj eq_refl _)))).
- lazymatch goal with |-YdG ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end.
- lazymatch goal with |-YdQ ?en _ _ _ =>exact(YCQ x en _ _ _ Key eq_refl eq_refl eq_refl)end.
Qed.




Definition YbGt(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(YaE YbGt YZ3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site YbGt YZ3 YRL=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YiNN op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=244 \/op=250) ->mapped mid ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YfD mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG mid bs pl rows n bo arr tx log builder msg fence first ->
Yabg mid ev val ->YasA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(Yagz op))mid site x ->YJ site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply YaS. }
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YP _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yako _ _ _ _(proj1(proj2(YauH op Op)))Mu R Mark)as(-> & ->).
destruct(Yb6V g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(Ynw mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yh2 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(YaJt mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YTC mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
rewrite(Ycoo op Op)in Here;destruct Here as(_ & <-).
refine(YbGZ u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
End QWe.

Module QaEL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QsK QaN.
End QaEL.

Module QaCQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QsK QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=Ygx op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Ygx op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition YalO op(q:prog 64):=match q with
|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost")
|panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args)
|_=>false end.
Example price_shapes op:(op=244 \/op=250) ->
forallb(YaE(YalO op)outside_price)(functions guestAst)=true /\
excludes_site(YalO op)outside_price(YdN(Yh(Yi7 op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QaCQ.

Module Qte.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QsK QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=Ygx op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Ygx op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.

Lemma YUB f:Ydv YhZ f=true ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->
f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply Ymf in M;cbn[YhZ map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.

Definition Yf8(a:S)bs pl rows n bo arr tx log builder msg fence first:=
w2n YF<=w2n bs /\Yah bs tx /\Yee a bs pl rows n bo arr tx log builder msg fence first.
End Qte.

Module QdFz.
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
Import QjY QGw QaEg QcGY QbeE QaIt Qax4 Qc0H QaA9 QaFF QeD QGm QY QT Qan QaK Qf7 QaE QaKk QQ Qa6 QbS Qab Qai QJ Qaa QN QdY Qa3 QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi9F input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yjs s bs tx msg fence first ev ->
evaluate(Yz,s)=(None,t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(YgM5 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YD h ev)by(unfold YD;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YbOk s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(YdPz input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top & _ & _ & Words).
pose proof(Ydte s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:Yo h hp)by(unfold Yo;rewrite G;exact Ptr).
destruct(Yeok input ctxt initial k h x z hp ev tx msg site args body ls rt v D
(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post & Keep).
exact(conj Post(Ygn s x z tx msg Rx Keep)).
- destruct(Yav9 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(_ & Cov & Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post & Keep & _).
exact(conj Post(Ygn s x z tx msg Rx Keep)).
Qed.
End QdFz.

Module QdFA.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA Qcj Qa9 QbA QaG QaR Qar QaO Qad QXu.
Open Scope N_scope.

Lemma Ykzn {F}(s:state 64 F)ev old msg left right:
Ybf s ev old ->Ybf s ev msg ->
List.Forall2(YaP s old)message_access_rows left ->
List.Forall2(YaP s msg)message_access_rows right ->
List.Forall2(YaP s msg)message_access_rows left.
Proof.
intros(A & B)(C & D)X Y.
assert(E:forall spec,List.In spec message_access_rows ->
Y8(memory s)old(record_offset spec)=Y8(memory s)msg(record_offset spec)).
{ intros spec[<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P & Width & Stride).
pose proof(proj1 K)as V.
assert(Same:Yv item=Yv other).
{ rewrite <-(YdX0 _ _ _ _ P),<-(YdX0 _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.

Lemma YkyO {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first old f low owns:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ybf s ev old ->Ybf s ev msg ->
YZ s bs tx old f low owns ->YZ s bs tx msg fence first owns.
Proof.
intros(hp & _ & _ & warm & Ptr & _ & _ & _ & Lower & Middle & Upper & End & _ & _ & _ & _ & W & _)
Old New(h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & O & R & V & Rest).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(Ykzn s ev old msg ws warm Old New V W).
Qed.
End QdFA.

Module QaN7.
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
Import QeD Qcj QY QeJ QaK Qaj Qk4 Qte QQ QbS Qab Qai QJ QdFz QdFA QjA QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YfPg {F}(s:state 64 F)ev(msg:word 64):=
(forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->
w2n data<scratchStart ->w2n msg+176<=w2n data) /\
(forall b len,Yef s ev b len ->w2n msg+176<=w2n b).

Theorem YitE input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->
Ybf s ev msg ->Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->YfPg s ev msg ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start U P Site Fetch Run Time(Floor & Order & Handles)Links Target Journal
(root & stack & tail & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(Nest & (X & (owns & R & Own) & Obs) & (Startup & _ & Access & Old) & _) &
_ & (R0 & Reads & Fields & Linked) & _ & Res & _) (LogFloor & PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YkyO s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
 
destruct(YaJ _ _ _ Nest)as((Fe & Gap & _) & _).
assert(Active:xinv ev rec[]l s).
{ destruct X as(Stack & (Packet & _) & Bank & Header).
refine(conj Stack(conj(conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(Yi9F input ctxt s0 k Yz s s t rec[]ev rec[]l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P(path_mapped _ _ _ _ M Site) (reached_root _ _)Fetch _ Target Order Floor
ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked)))Journal _ Run).
- refine(conj(single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links)))Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as <- <-|inversion Bad].
exact(conj(proj1(Own ev rec(or_introl eq_refl)base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_ & other & Ro & Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End QaN7.

Module Qap4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb QJn Qs2 Qba Qbk QaU QG Qaf QJ QQ QT QN Qao Qaz Qau Qaj QaG Qae QdY Qa6 Qht QaqP QaQ9 Qch QJz Qab Qaa.
Import QP5 Qac Qag.
Import Qbcf Qbch QeD Qnz QGB QBZ QU QaK Qby QeH Qah QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YUr input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d body en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yah bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q & st & Q & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
destruct(YCZ input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yam _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(YBd start st M(Qau.Yad _ _ _ D)Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(Ylm input ctxt s0 k d _ en D Site Later)as(base & BG & K).
rewrite B in BG;injection BG as <-.
pose proof(YlI bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(Yam _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.

Theorem Yi9s input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path(R & Ix & Fields & Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YUr input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order & K & Before & After & Cap).
destruct Key as[Sep|Created].
- assert(Range:Yol tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(Ya25 en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New & Index & Floor & All & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(Ya3n en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New & Index & Floor & All & _ & High & _).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End Qap4.

Module Qbiw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa06 QhC QNR QT Qap4 QaK QQ QJ QaYM QN Qaq QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Theorem YaAg input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_destroy_storage)en ->
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first /\
Yb4 t bs tx msg fence first ca /\YKi en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M(R & Ix & Order & Links)Key J Run.
destruct(YUr input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(SK & K & Before & After & Cap).
pose proof(YaqE en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y13 en t bs pl rows n bo arr tx log builder msg fence first ret
M R Ix Order Links SK K Before After J Cap Run)as(T & I & F & A & High & Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yb2 en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End Qbiw.

Module QXQ.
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
Import Qi7 QdV QbL QaB QT QU Qm7 QaK Qap QTN Qap0 QFC Qbu Qaj QaiY QZh Qj9 Qsb QpV QsK QQ QbZ Qbp Q8H QKg Qc2 Qab Qai Qaf Qao QL2 QJ Qbv QfY Qac Qbs Qgh Qnu Qaa QaG QN QkW QoD Ql2 QG QaO Qam QacX Qach.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition YFw {F} initial(s:state 64 F)tx key:=
account_key_phase initial s tx key \/ YeR s tx 8 20 key.

Lemma readable_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->
YFw phase s tx key ->YFw phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(Ynf s t tx 8 20 key E B)].
Qed.
Theorem YdPC {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->YFw phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(phase=true ->YFw false t tx key).
Proof.
intros R Tables[Old|Res]M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt & Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(YaDQ s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Tables Res K Run)as(Rt & Next).
split;[exact Rt|intro E;right;exact Next].
Qed.

Theorem YcxG input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->YFw true en tx target ->
Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")(Ymp(Yh guestFn_get_account_optional))en result rv eq_refl Run)as(after & Mark & Tail).
pose proof(YdPC true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(YalE en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YaeJ en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Ywm)by(unfold Ywm;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW en after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en(Ymp(Yh guestFn_get_account_optional))after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yxt _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdPC false m z bs pl rows n bo arr tx log builder msg fence first target Rm(readable_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz & _).
pose proof(YalE m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YaeJ m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya4 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YdjP input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite <-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.

Theorem YHS input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall key,YFw true s tx key ->Ya s(strlit "addr")key ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yahb input ctxt s0 k s t ret D Root Run)as(args & ls & result & z & A & L & Get & HighK).
pose proof Run as Run1;rewrite Yvf in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If YpQ YfY panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yvf;exact(reached_root _ _)).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs & b & ls1 & rt & v & mid & last & A1 & L1 & Visit & Get1 & _ & _ & _).
rewrite A in A1;injection A1 as <-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0 & -> & Lm & _).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(Qaa.Yn _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YcxG input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.

Theorem Ya7T input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YFw true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(YHS input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Run _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YBb o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Definition Y4d(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
Yak en bs pl rows n bo arr tx log builder msg fence first /\YFw true en tx key /\Ya en(strlit "addr")key.

 
Lemma YgNf input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
mapped start' ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
Y4d(set_locals ls(dec_clock x))) ->
YcC root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Ya7T input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.

Lemma Ya7U input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y4d(set_locals ls(dec_clock x))) ->
YcC(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Y4d(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YrB a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(YgNf input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(Yae7 input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)YcRK YcRJ Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QXQ.

Module QQC.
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
Import Qi7 QhC QblH QAs Qb9 QVU QT QU Qan Qvz QbZ Qai QJ Qag Qaa QN Qaq QdY QG Qad.
Import Qnl QeD Q2R QazK QPl Qab Qbo Qac QQ Qap4 QzY QaK QeH QXQ.
Import Qbn QaA Qjc Qbm QbW Qaf3 Qar QaT Qbb QaO QaI Qa9 Qcd.
Import QaG QN1 QeR QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YbIg input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")ca ->YcL bs ca ->
w2n YF<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(YKR input ctxt initial k getter s s t ret Tables D Site
(reached_root _ _)I _ _ _ _ Call).
- intros u w Frame L.
exact(Yeb u w bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live & Indexes & Ord & Links)F.
exact(YrL u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(Yb9n input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D(Yn _ _ _ _ _ _ Site At)U P ltac:(lia)L Floor(Ad ca Addr)Key Opt).
Qed.

Lemma Yav7 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YbS s bs tx ->w2n key+27<=w2n bs+80 ->Y7S true s tx key.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.

Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YbsP input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yz d ->reached Yz d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Tables t /\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:YFw true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(YvE bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(Yav7 s bs pl rows n bo arr tx log builder msg fence first ca(proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(YbIg input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(Yb2 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created)as Kg.
destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Kg Floor Get ltac:(lia))as(New & Keep & _).
exact(conj New(or_intror(Yb2 g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb2 z u _ _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi9s input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as(Final & High).
split;[exact(Yeb last t _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(YHS input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Visit)
(proj1(Yeb s g _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I))ca(readable_frame true s g tx ca E Phase)Arg
ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp)Fit H U P Get ltac:(lia)).
Qed.
End QQC.

Module Qc6h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbe QY QT Qbpt Qbwv QcYD QU Qdl QaD QQ Qbc Qab Qac Qag Qaf QJ Qei QaG Qaa QN Qaz Qby Qam Qae4 Qae.

Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation set_account := (Yh guestFn_set_account).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Abbreviation journal_set := (Yh guestFn_jset).
Local Abbreviation Yxy := (Yh guestFn_sk_make).

Import SourceSemantics.
Import QbXM Qs2 QeH Qah Qba Qbcb Qau QG Qaj.
Local Opaque evaluate guestAst Yi.

Definition YeLE {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
(forall u,reached commit en journal_set u ->R u) /\
(forall u,reached commit en clear_storage u ->
R u /\(forall z,reached clear_storage u table_set z ->R z) /\
(forall z,reached clear_storage u journal_del z ->R z)).

Example commit_journal_stable:keeps_key(strlit "journal")Ydm commit=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YjNM input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
YeLE en R log ->YeiT en R bs log.
Proof.
intros D start M Visit R(J & Writes & Clear).
pose proof(YN _ _(proj1 M)_ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->YeCI u log).
{ intros body u Kind At.
destruct(YeWa start u body M(Qau.Yad _ _ _ D)
Kind(Yn _ _ _ _ _ _ Visit At))as(hp & buf & _ & _ & _ & _ & Cap).
split;[|exact Cap].
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _(or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru & Setters & Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+ intros z Key.
destruct Ru as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
exact(YgaB input ctxt s0 k u bs D(Yn _ _ _ _ _ _ Visit At)BG _ z Key).
+ intros z Del;exact(conj(Deletes z Del)(Binding _ _(or_intror eq_refl)(Yn _ _ _ _ _ _ At Del))).
Qed.
End Qc6h.

Module Qc6i.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb Qs2 Qb4 Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcI Qdg Qa02 Qa03 QaD QeH Qau Qaj QaG Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import Qc6h QJn Qht QbXM Qbpt QIr Qab Qag Qac.
Local Opaque Yi guestAst.
Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_set := (Yh guestFn_jset).

Example write_after_init:
Ye0 Yd6 ProofBatch0086.Qs2.YZE
ProofBatch0086.Qs2.YaiN journal_set=false.
Proof. vm_compute;reflexivity. Qed.

Theorem YjNT input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start commit en ->
(body=journal_set \/body=clear_storage) ->reached commit en body u ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yak u bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J(hp & old & fresh & warm & _ & _ & Limit & Positive & TF & FM & MF & End & B & T & _).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Ye0 Yd6 ProofBatch0086.Qs2.YZE
ProofBatch0086.Qs2.YaiN body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad(Yn _ _ _ _ _ _ Root Visit))as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YCZ input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & _).
pose proof(Yam _ _ JK _ _ _ _(YN _ _ C _ _ Init)Stable Path)as FromInit.
pose proof(Yam _ _ JK _ _ _ _(YN _ _ C _ _ Root)commit_journal_stable Visit)as FromCommit.
rewrite <-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as <-.
pose proof(YlI bs ltac:(lia));lia.
Qed.

Theorem Ygr7 input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start commit en ->
YeLE en(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first)log ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(YjNM input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal & Clear).
refine(Y1w en t(fun st=>memory st a=memory en a)ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite <-Old.
assert(Tables:Yak u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(YjNT input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before & After & Buffer).
destruct Kind as[->| ->].
+ destruct(Journal u At)as(_ & Log & Cap).
exact(Ybkc en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+ exact(YgWB u v bs pl rows n bo arr tx log builder msg fence first val a(path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End Qc6i.

Module Qc6j.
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
Import QQ QG QfE QMi QiB QaN QbO QcA Qdw Qaw Qf9 Qax Qaa QJ Qaf Qao QcS Qbi Qjv Qau Qaj QN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QLN QT.
Definition YdHU(p:prog 64):=match p with
|DecCall k One f[Var Local addr]_ =>
bool_decide(k=strlit "a") && bool_decide(f=strlit "get_account") && bool_decide(addr=strlit "addr")
|_=>false end.
Example nonce_heap_checks:
forallb(YaE YdHU QiB.writer_family)(functions guestAst)=true /\
forallb(YaE YdHU Yjl)(functions guestAst)=true /\
excludes_site YdHU Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgaW {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_increment_nonce)s ->
Yf4 s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers & Init & First).
exact(Ya0j start s YdHU(Yh guestFn_increment_nonce)M
Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End Qc6j.

Module Qa8H.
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
Import QbP QT Qa2 QTI QdK QQ QhJ QNg QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Example is_account_alive_frame_globals:
call_global_check(strlit "ev")(enabled(YEu(strlit "ev")))(Yh guestFn_is_account_alive)=true /\
call_global_check(strlit "cur_cont")(enabled(YEu(strlit "cur_cont")))(Yh guestFn_is_account_alive)=true /\
call_global_check(strlit "evm_empty")(enabled(YEu(strlit "evm_empty")))(Yh guestFn_is_account_alive)=true /\
call_global_check(strlit "frame_mem_ptr")(enabled(YEu(strlit "frame_mem_ptr")))(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check YbGu(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbHt {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->Yll sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)Ya35 Yaq9(YaVj sp))as Env.
exact(Yp8 _(YSw sp)_ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.

Theorem Y3F {F}(s t:state 64 F)r:
code s=Yi ->evaluate(Yh guestFn_is_account_alive,s)=(r,t) ->
forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1 & G2 & G3 & G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbD _ _(@Yms F _)_ G1 s t r C Run).
- exact(YbD _ _(@Yms F _)_ G2 s t r C Run).
- exact(YbD _ _(@Yms F _)_ G3 s t r C Run).
- exact(YbD _ _(@Yms F _)_ G4 s t r C Run).
Qed.
End Qa8H.

Module QbuB.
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
Import Qa8H QjC Qbe QT Qwa QqB QU Qm7 QaK Qap Qap0 QFC QqC Qbu Qaj QaiY QZh Qj9 Qsb QpV QsK QQ QbZ Qbp Qab Qai Qao QJ Qbv Qaa QUA QaG QN Qatj QkW QG Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem Yji4 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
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
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Y3F en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(YoF o last _ ev rec eq_refl(YBb o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.

Lemma Yd9Z:YpF(Yh guestFn_is_account_alive).
Proof. unfold YpF,Yagw;intros k I;cbn[YHv map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yd9S:complete_pairs(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ygc7 input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
mapped start' ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z /\
ga_rt(set_locals ls(dec_clock x))) ->
YcC root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yji4 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yd9U input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
YcC(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrB a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(YrB a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(Yn _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Ygc7 input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(Yae7 input ctxt s0 k lower _ z _ r D U P(Yn _ _ _ _ _ _ Site Rp)Yd9Z Yd9S Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QbuB.

Module QaQI.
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
Import Qi7 QdV QbL QaB QT QU Qm7 Qap QTN Qap0 QFC Qbu Qaj QaiY QZh Qsb QpV QQ QbZ Qbp Q8H QKg Qc2 Qab Qai Qaf Qao QL2 QJ QfY Qac Qbs Qgh Qnu Qaa QaG QN QkW QoD Ql2 QG QaO Qam QacX Qach.

Import QbuB QXQ QsK QaaD Qj9 QaK Qa3 Qis QaV Qbv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YRN root(h:S)f(Seed:S->Prop):=
forall site args x p ls rt,YJ site f args ->lreach root h site x ->
QJ.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).


Lemma Ydr8 input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
YRN(before_mark mark body)h(strlit "get_account")Y4d ->
Yha(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Ya7T input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QaQI.

Module QKT.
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
Import QT Qa2 QTN QFC QQ QeV QaLX QhJ Qaf QJ Qe4 QNg QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).

Example nonce_keys_check:
List.forallb(fun k=>call_global_check k(enabled(YEu k))nonce_copy_tail)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Example nonce_evm_check:evm_free Yeu nonce_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaPF {F}(s t:state 64 F)sp v:
mapped s ->Yll sp(globals s) ->evaluate(nonce_body,s)=(Some(panSem.Return v),t) ->
forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Sp Run k In.
assert(Shape:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)by reflexivity.
rewrite Shape in Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
rewrite(f_equal globals Frame:globals t=globals last).
pose proof nonce_keys_check as All;rewrite List.forallb_forall in All.
rewrite(YbD _ _(@Yms F k)nonce_copy_tail(All k In)_ _ _(YN _ _(proj1 M)_ _ Post)Tail).
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:try solve[apply(Ysn(set_locals ls(dec_clock s))mid _(proj1 M)Get);auto 5].
change(Yll sp(globals s))in Sp.
unfold Yll,scratch_key in Sp;rewrite Sp;exact(YJO(set_locals ls(dec_clock s))mid sp value M Sp Get).
Qed.
End QKT.

Module Qa9V.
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
Import QQC QdY QeD QU Qan Qc6i Qc6h Qc6j QcA QT QbXM QaQI QKT Qau QaK Qap Qaj QaiY QaD QfE Qj9 Qsb QsK QQ QbZ QeV QaLX Qab QXQ Qai Qao QJ QfY Qac Qis Qaa QaG QN QkW Qa3 QG Qaz Qad Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).

Definition Ygso(s:S):=
forall en,reached nonce_body s(Yh guestFn_modify_state_commit)en ->
exists bs pl rows n bo arr tx log builder msg fence first,
YeLE en(fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first)log.

Definition Yf9D(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first addr,
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
Ya s(strlit "addr")addr /\Ycv bs tx msg fence first s addr /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs.

Definition YdHP(s:S):=Ygso s \/Yf9D s.
Definition YawY(s:S):=(Y4d s /\Ygso s) \/Yf9D s.

Theorem Yb4q input ctxt s0 k(d s t o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d nonce_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YG ev ->w2n rec+104<=w2n ev ->YawY s ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I.
pose proof(Yn _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & Tables & Addr & Key & J & Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeK s ev rec(proj1(proj1 I)))as(sp & Sp & Bound & Cap).
destruct(YbsP input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_ & High).
refine(YBb o s t ev rec Fr Gap(YaPF s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
intros a Hi;exact(High a ltac:(lia)ltac:(lia)). }
destruct Seed as((bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Phase & Addr) & Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(YgaW start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeK s ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
refine(YBb o s t ev rec Fr Gap(YaPF s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
refine(Ye1T s t ret(fun x=>H x /\Yf4 x)H Ms
(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yl v) /\Yf4(Yl v));rewrite E;exact A.
- intros u v E A;change(H(Yl v));rewrite E;exact A.
- intros en last v At Frame Arg(Old & Heap)Get.
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+ intros a Hi;rewrite <-(Old a Hi).
exact(YHS input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key
(readable_frame true s en tx key Frame Phase)(Arg key Addr)
ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+ exact(Yvw QG.entry_call start 0(proj1 Map)Base
(YuT start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I(N.le_0_l _)Heap).
- intros pre At(_ & hp & Ptr & _ & Hi & Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old & h & Ptr & Lo & _) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+ intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+ unfold Yo in Before;rewrite Ptr in Before;injection Before as <-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old & _)Edit a Hi.
destruct(Sites en At)as(b & p & r & count & out & ar & tr & l & bu & m & f & fst & Layout).
rewrite <-(Old a Hi).
exact(Ygr7 input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map
(Yn _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.

Lemma YfP0 input ctxt s0 k lower(a u h o:S)ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->
YRN(body)h(strlit "increment_nonce")YawY ->
Yha(body)h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd At)(YMU x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yb4q input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(YoF o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.
End Qa9V.

Module Qbix.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa9I QcaH Qks QY QT QU QaY Qaf QJ Qac Qaa QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yb6N(s:S)ca body(u v:S):Prop:=
reached YfX s body u /\Ya u(strlit "addr")ca /\
exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).

Definition Yken(s:S)ca z:Prop:=
exists a b c d e f,
Yl a=Yl s /\Yb6N s ca(Yh guestFn_destroy_storage)a b /\
Yl c=Yl b /\Yb6N s ca(Yh guestFn_mark_account_created)c d /\
Yl e=Yl d /\Yb6N s ca(Yh guestFn_increment_nonce)e f /\
Yl z=Yl f.

Theorem YaYh(s z:S)m ca:
code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->
Yj s m 32=panSem.Word ca ->evaluate(YfX,s)=(None,z) ->
Yken s ca z.
Proof.
intros C M K Cell Prefix.
assert(Site:reached YfX s Yau4 s).
{ eapply reached_child;[apply reached_root|].
unfold YfX;cbn[Yh guestFn_start_child body].
lazymatch goal with |-child_run(If ?g ?a ?b)_ _ _ =>
exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end. }
rewrite evaluate_eqn in Prefix;cbn[YfX Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix.
destruct(YfLj s z m ca C M Cell Prefix)as(x & fin & At & Eq & Target & Writes & Out).
pose proof(Yn _ _ _ _ _ _ Site At)as W.
destruct(Ya3 _ _ _ _ Writes)as(y & Delete & More).
destruct(Ya3 _ _ _ _ More)as(w & Mark & Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(YblS x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca
(YN _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a & b & v & P & A & Addr & Del & B & Ty).
destruct(YblS y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca
(YN _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c & d & v' & Q & D & Adr & Mk & E & Tw).
destruct(YblS w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca
(YN _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e & f & v'' & R & F & Arg & Inc & G & _).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply Yn;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply Yn;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(Yn _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qbix.

Module QbHo.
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
Import QzH QkI Qqi QY QT Qkb Qau QaK QZ Qap Qbu Qaj Qj9 QpV QQ QeV Qat Qab Qai QfO Qao QJ Qis Qaa QN QkW Qa3 QG Qet QnL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YcOu input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->
Yha(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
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
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Order & _).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(YOX(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & -> & Lo & Hi & Gm).
destruct(YUk(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
split.
- refine(YeFm x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold YwE;lia.
- apply(Yio x z ev);[| |exact(proj2 Ix)].
+ change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ intros i I;unfold Ymm in I;unfold Yj;apply Outside;unfold YwE;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbHo.

Module QbAd.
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
Import QbpH QY QT Qn9 QU QZ Qap QaF QbV QTs Qbr QatO Qj9 Qsb QQ Qpp Qab Q3J Qao Qbv Qag Qj6 QxF QN Qam Qav Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Definition qroom {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x /\Yh3 x ev.

Lemma Yb7r {F}(o x z:state 64 F)ev rec:
Yx z=Yx x ->qroom o ev rec x ->qroom o ev rec z.
Proof.
intros D(Ix & Fit);split;[exact(YoF o x z ev rec D Ix)|].
refine(YXB x z ev Fit _);intros;unfold Yj;now rewrite(f_equal fst D:memory z=memory x).
Qed.

Lemma YhYI {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "charge_state_gas")args ->
YcC root start(qroom o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At(Ix & Fit)Enter Body Fl.
split;[exact(YaAb root start o ev rec site args M Fe Gap Here x p ls rt r z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx & _) & _).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YdXY(set_locals ls(dec_clock x))z ev _ YabE r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
refine(YXB x z ev Fit _).
intros i[-> | ->];apply Kp;right;right;[exists 16|exists 232];cbn;tauto.
Qed.

Lemma YkMM {F}(x z o:state 64 F)ev rec r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->
qroom o ev rec z.
Proof.
intros Mx Fe Gap(Ix & Fit)Run Flow.
split;[exact(Ybj2 x z o ev rec r Mx Fe Gap Ix Run Flow)|].
destruct Ix as((Sx & Ox) & Bx).
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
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
refine(YXB x(set_locals(locals x)u)ev Fit _).
intros i I;apply Keep;intros j J Eq;apply Ydg in Eq;
change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
Qed.

Lemma YloP {F}(x z o:state 64 F)ev rec a e r:
YuS[64;72;184]a e=true ->YG ev ->w2n rec+104<=w2n ev ->
qroom o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->qroom o ev rec z.
Proof.
intros Sq Fe Gap(Ix & Fit)Run Flow.
split;[exact(Ybly x z o ev rec a e r Sq Fe Gap Ix Run Flow)|].
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(YXB x z ev Fit _).
intros j J;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro Eq.
apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in In;intuition lia.
Qed.
End QbAd.

Module Qamf.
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
Import Qci QjN QT Qke QaaD QaQI QbHo QKT Qa9V QAZ QaK Qap Qbu Qaj QBF Qj9 Qsb QsK QQ QeV Qab Qai Qao QJ Qis Qaa QN Qa3 QG QRJ Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark YrQ YcN).
Definition YRf f:=YNR f ||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked YRf prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfdC input ctxt s0 k lower(a u h o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a YcN h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->
YRN prefix h(strlit "increment_nonce")YawY ->
Yha prefix h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z YrQ YcN site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yb4q input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(YoF o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Import Qb8.
Definition tail_active(h:S):=exists ev rec,Yaw h ev rec.
Definition tail_sites(o:S)ev rec(h:S):=
YRN prefix h(strlit "increment_nonce")YawY /\
forall w last ex,tail_active h ->reached YcN h Yhr w ->qbb o ev rec w ->
evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.

Lemma Ylwo input ctxt s0 k lower(a u h last o:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a YcN h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->tail_sites o ev rec h ->qbb o ev rec h ->
evaluate(YcN,h)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap(Seed & Launch)I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as M.
assert(W:Ybqw o ev rec prefix h YRf).
{ intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(YfdC input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(YcOu input ctxt s0 k lower a u h o ev rec YrQ YcN site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YCt _ _ _ sc_cut YcN h h last _ ex(reached_root YcN h)Run)as[Pre|(w & lst & Path & Site & Bind)].
{ exact(YaHz h last o ev rec _ _ YRf tail_covered M Fe Gap W I Pre eq_refl). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YaHz h pre o ev rec _ None YRf tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(YoF o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Sc & Ret)|(_ & Sc)].
- exfalso;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;discriminate Ret.
- exact(YgC o lst last ev rec Exit(Launch w lst ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 I))))(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Iw Sc)).
Qed.
End Qamf.

Module Qcb3.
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
Import Qi7 QjY QaLU Qas QT QU Qape Qan Qap Qaj Qhk Qj9 Qsb QKZ QQ QbZ Qa6 Qab Qai QJ QeR QfY Qaa QaQ0 QaG QN QkW QG Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Theorem YduC input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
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
pose proof(YgC o ex en ev rec eq_refl Ix)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(exact(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).

pose proof(Y1a input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
pose proof(proj1(YaSV input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.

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
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(Ya8Z en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.

Theorem YiGO input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
exact(YduC input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr ltac:(lia)).
Qed.
End Qcb3.

Module Qa8I.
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
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition has_room {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x /\Yh3 x ev.

Lemma Ycm8 {F}(x z:state 64 F)ev:
YG ev ->Yh3 x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->Yh3 z ev.
Proof.
intros(L & H & _)Fit K.
change scratchEnd with 2965299200 in H.
apply(YXB x z ev Fit);intros i I;unfold Yj;apply K.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YeSV input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yiu)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yiu,ex)=(Some(panSem.Return v),ef) ->
forall q,w2n rec<=w2n q ->memory ef q=memory ex q.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(YZ4 ex ef v(fun y=>rjbL o ev rec y /\memory y q=memory ex q)Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E _ _(Bx & Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx & Fx);split;[exact(YcnA x y o ev rec Fe Gap Step Bx)|].
destruct Step as(hp & stop & HF & G & Hi).
rewrite <-Fx;apply Hi.
destruct(YeK x ev rec(proj1(proj1 Bx)))as(sp & _ & Lo & Bound);lia. }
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
2:{
exact(YduC input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(YoF o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdD ex en _ _ eq_refl Idx)Order eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body q Above). }
exact(conj W(conj Buf(Yae7 input ctxt s0 k lower en z ec _ D U P Re YbF1 YbF0 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.

Theorem YkfE input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yiu)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yiu,ex)=(Some(panSem.Return v),ef) ->
Yh3 ex ev ->Yh3 ef ev.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run Fits.
apply(Ycm8 ex ef ev Fe Fits).
intros q Above.
exact(YeSV input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q ltac:(lia)).
Qed.
End Qa8I.

Module QbY3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qap QZ QxF QY Qa8I Qj9 Qsb Qag QbAd.
Import Parameters SourceSemantics.
Open Scope N_scope.

 
Definition parent_watch {F}(origin:option(state 64 F))(x:state 64 F)ev:=
match origin with
|None=>Yh3 x ev
|Some s=>Yj x ev 112=Yj s ev 112
end.

Definition YapJ {F}(origin:option(state 64 F))(o:state 64 F)ev rec x:=
qbb o ev rec x /\parent_watch origin x ev.

Lemma Ybmy {F} origin(x z:state 64 F)ev:
YG ev ->parent_watch origin x ev ->
(forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_watch origin z ev.
Proof.
destruct origin as[s|];[|exact(Ycm8 x z ev)].
intros(_ & Roof & _)Eq Keep;change scratchEnd with 2965299200 in Roof.
unfold parent_watch,Yj in *;rewrite Keep;[exact Eq|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yfio {F} origin(o x z:state 64 F)ev rec:
Yx z=Yx x ->YapJ origin o ev rec x ->YapJ origin o ev rec z.
Proof.
intros E(B & Watch);split;[exact(YoF o x z ev rec E B)|].
destruct origin.
- unfold parent_watch,Yj in *;rewrite(f_equal fst E:memory z=memory x);exact Watch.
- exact(proj2(Yb7r o x z ev rec E(conj B Watch))).
Qed.
End QbY3.

Module Qcla.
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
Import QzH QcA QkI Qqi QT Qke Qc6i QaQI QQC QbHo QKT Qc6j Qa9V QbAd QAZ Qamf Qkb Qau QaK Qap Qbu Qaj QfE Qj9 Qsb QsK QQ QbZ QeV Qat QaLX Qab QXQ Qai Qa8I QfO Qao QJ QfY Qac Qis QxF Qaa QN QkW Qa3 QG Qad Qam QnL.
Import QbY3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).

Theorem YdHX saved input ctxt s0 k(d s t o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d nonce_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YG ev ->w2n rec+104<=w2n ev ->YawY s ->qbb o ev rec s ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I Fits.
apply(Ybmy saved s t ev Fr Fits);intros cell Above.
pose proof(Yn _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & Tables & Addr & Key & J & Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeK s ev rec(proj1(proj1 I)))as(sp & Sp & Bound & Cap).
destruct(YbsP input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp
D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_ & High).
exact(High cell ltac:(lia)ltac:(lia)). }
destruct Seed as((bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Phase & Addr) & Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(YgaW start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YeK s ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).

set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
enough(Final: H t)by exact(Final cell ltac:(lia)).
refine(Ye1T s t ret(fun x=>H x /\Yf4 x)H Ms
(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yl v) /\Yf4(Yl v));rewrite E;exact A.
- intros u v E A;change(H(Yl v));rewrite E;exact A.
- intros en last v At Frame Arg(Old & Heap)Get.
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+ intros a Hi;rewrite <-(Old a Hi).
exact(YHS input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key
(readable_frame true s en tx key Frame Phase)(Arg key Addr)
ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+ exact(Yvw QG.entry_call start 0(proj1 Map)Base
(YuT start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get
Logic.I(N.le_0_l _)Heap).
- intros pre At(_ & hp & Ptr & _ & Hi & Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old & h & Ptr & Lo & _) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+ intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+ unfold Yo in Before;rewrite Ptr in Before;injection Before as <-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old & _)Edit a Hi.
destruct(Sites en At)as(b & p & r & count & out & ar & tr & l & bu & m & f & fst & Layout).
rewrite <-(Old a Hi).
exact(Ygr7 input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map
(Yn _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.

Local Abbreviation prefix:=(before_mark YrQ YcN).
Lemma YhgS saved input ctxt s0 k lower(a u h o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a YcN h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->
YRN prefix h(strlit "increment_nonce")YawY ->
Yha prefix h(YapJ saved o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix & Fits)Enter Body Fl.
split;[exact(YfdC input ctxt s0 k lower a u h o ev rec site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z YrQ YcN site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YdHX saved input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(YoF o x _ ev rec eq_refl Ix)Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Lemma YgYj saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->
Yha(before_mark mark body)h(YapJ saved o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix & Fits)Enter Body Fl.
split;[exact(YcOu input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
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
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Order & _).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(YOX(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & -> & Lo & Hi & Gm).
destruct(YUk(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
apply(Ybmy saved x z ev Fe Fits);intros addr A;apply Outside;unfold YwE;lia.
Qed.
End Qcla.

Module QMa.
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
Import QhC QzY QVd Qb9 QaJT QeH Qks QY QU Qbiw Qa9V Qbix Qan QaK Qap QaiY Qj9 Qsb QQ QbZ Qab Qai QJ Qac Qag Qaa QN QkW QdY QG Qae.
Import Qcla QbY3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yasx(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca,
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "cm")m /\Ya s(strlit "kind")(n2w 2) /\
Yj s m 32=panSem.Word ca /\Yb4 s bs tx msg fence first ca.

Lemma Ync(x y:S)bs pl rows n bo arr tx log builder msg fence first ca:
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Yb4 u bs tx msg fence first ca in
Yl y=Yl x ->Tables x ->Key x ->Tables y /\Key y.
Proof.
intros Tables Key Eq Tbl K;split.
- exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yb2 x y bs tx msg fence first ca(Ya1 x y _ _ _ _ _ Eq)K).
Qed.

Theorem YbsQ input ctxt s0 k lower(d u s z o:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz d ->reached Yz d YfX s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->mapped s ->Yasx s ->qbb o ev rec s ->
evaluate(YfX,s)=(None,z) ->qbb o ev rec z /\Yj z ev 112=Yj s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & T & J & Floor & Cm & Kind & Cell & K)I Pre.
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
as(Tb & Kb & _ & High & _).
destruct(Ync b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & _).
pose proof(Yb2 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ync v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(Ya4 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:YawY e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re
(proj1 journal_globals_fixed))Jd)Floor)))). }
destruct(YeK s ev rec(proj1(proj1 I)))as(sp & _ & Bound & Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yy)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),
High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia]. }
assert(Ie:qbb o ev rec e).
{ refine(YBb o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(Y93 c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In),
(f_equal globals B:globals c=globals b),
(Y93 a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(YgC o f z ev rec F(Yb4q input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yj state ev 112)F:Yj z ev 112=Yj f ev 112).
refine(YdHX(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Ybmy(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QMa.

Module Qcb4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QEr Qks QT QU Qjn QJ Qac QN QCP Qajf Qav QcE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QKj QeV QGE QAZ Qag QQ Qaa.

Lemma Yh02(s t:S)err:
code s=Yi ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->
exists z,reached(Yh guestFn_start_child)s YfX(YjA s) /\
evaluate(YfX,YjA s)=(None,z) /\Yx t=Yx z.
Proof.
intros C Run;rewrite start_child_exn_shape in Run|-*.
destruct(Yara true _ _ _ _ _ _ err Run)as(v & u & [= <-] & B & ->).
lazymatch type of B with evaluate(?q,_) = _ =>change(evaluate(q,YjA s)=(Some(Exception evm_tag err),u))in B end.
destruct(YEM YfX _(YjA s)u err C ltac:(vm_compute;reflexivity)B)as(z & Pre & Tail).
exists z;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
split;[exact Pre|].
destruct(YIP _ _ _ _ _ Tail)as[(r & _ & Guard)|(v & Guard & Rest)].
- destruct(Ycoe _ _ _ _ _ _ Guard)as(M & G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
rewrite(evaluate_code_invariant _ _ _ _ Pre)in Cv;change(code v=code s)in Cv;rewrite C in Cv.
destruct(YEM panLang.Skip _ v u err Cv eq_refl Rest)as(w & Skip & Start).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(YEM Ya89 _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(y & Open & After).
exact(YcHc y u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.
End Qcb4.

Module QaL0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QaHA Qks QY QT QU QMa Qcb4 QAZ Qan QaK Qap Qaj Qj9 Qsb QQ QeV QKj Qab Qai QJ Qac Qag Qaa QN QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yawb(s:S):=
exists bs pl rows n bo arr tx log builder msg fence first m ca,
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "cm")m /\
Yj s m 32=panSem.Word ca /\Yb4 s bs tx msg fence first ca.

Definition YaHQ(s:S)msg:=
exists bs pl rows n bo arr tx log builder fence first m ca,
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YF<=w2n bs /\
Ya s(strlit "cm")m /\
Yj s m 32=panSem.Word ca /\Yb4 s bs tx msg fence first ca.

Lemma Ya48 msg(s t:S)err:
code s=Yi ->YaHQ s msg ->evaluate(Yhr,s)=(Some(Exception evm_tag err),t) ->
exists en z,(YaHQ en msg /\Ya en(strlit "kind")(n2w 2) /\
FLOOKUP(locals en)(strlit "cm")=FLOOKUP(locals s)(strlit "cm")) /\reached Yhr s YfX en /\Yl en=Yl s /\
evaluate(YfX,en)=(None,z) /\Yx t=Yx z.
Proof.
intros C(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & T & J & Floor & Cm & Cell & K)Run;unfold Yhr in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]last]eqn:Body;[destruct r|];try discriminate Run.
1: destruct(negb _)in Run;discriminate Run.
injection Run as -> -> <-.
assert(At:reached Yhr s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)];exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]. }
change(extra.OPT_MMAP(eval s)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
destruct(FLOOKUP(locals s)(strlit "child_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "child_mem_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
destruct(Yh02(set_locals ls(dec_clock s))last err C Body)as(z & R & Pre & Data).
exists(YjA(set_locals ls(dec_clock s))),z.
split.
{ subst ls;split;[|split;[reflexivity|rewrite Cm;reflexivity]];exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca.
lazymatch goal with |-Ybu ?en _ _ _ _ _ _ _ _ _ _ _ _ /\ _ =>destruct(Ync s en bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts & Ks)end.
exact(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell Ks))))). }
exact(conj(Yn _ _ _ _ _ _ At R)(conj eq_refl(conj Pre Data))).
Qed.

Lemma Yi9L(s t:S)err:
code s=Yi ->Yawb s ->evaluate(Yhr,s)=(Some(Exception evm_tag err),t) ->
exists en z,Yasx en /\reached Yhr s YfX en /\Yl en=Yl s /\
evaluate(YfX,en)=(None,z) /\Yx t=Yx z.
Proof.
intros C(bs & pl & rows & n & bo & arr & tx & log & builder & msg & Seed)Run.
assert(At:YaHQ s msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder;exact Seed).
destruct(Ya48 msg s t err C At Run)as(en & z & ((b & p & rs & ct & out & ar & tr & l & build & fence & first & m & ca & T & J & Floor & Cm & Cell & K) & Kind & _) & Rest).
exists en,z;split;[|exact Rest].
exists b,p,rs,ct,out,ar,tr,l,build,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))).
Qed.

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
Lemma YdAr input ctxt s0 k lower(a u w last o:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->
Yawb w ->qbb o ev rec w ->
evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last /\Yj last ev 112=Yj w ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yi9L w last ex(proj1 Mw)Seed Run)as(s & z & Ready & At & Frame & Pre & Data).
destruct(YbsQ input ctxt s0 k lower a u s z o ev rec D U P Root
(Yn _ _ _ _ _ _ Rd At)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw At)
Ready(YgC o w s ev rec Frame I)Pre)as(Q & Slot).
split;[exact(YoF o z last ev rec Data Q)|].
unfold Yj in Slot|-*;rewrite(f_equal fst Data:memory last=memory z),Slot,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.

Lemma YdAq input ctxt s0 k lower(a u w last o:S)ev rec ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->
Yawb w ->qbb o ev rec w ->
evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(YdAr input ctxt s0 k lower a u w last o ev rec ex
D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End QaL0.

Module Qa5Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qax3 Qaxy Qaw9 Qaws Qdm Qb2 Qafj QdC QT QU Qb7 Qau QKS Qaj QcGq QOo QcB QQ Qab QJ Qaa QN QG Qagm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import panLang.
 
Theorem YhIn input ctxt s0 k b t bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->reached QG.entry_call start YaW b ->
evaluate(Yk3,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO b bo arr pl rows n bs cell ->
YbO t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(YhG start M(Yad _ _ _ D)(YhK _(proj1 M)Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YX8 b t Yk9(proj1 Mb)Run)as(ls & rv & z & Body & -> & Rs & Entry).
set(sys:=set_locals ls(dec_clock b))in *.
assert(Site:reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply Yn;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Rb Site)as Root.
destruct(YeAy input ctxt s0 k b sys D Rb Site U P)
as(_ & _ & _ & _ & _ & _ & ws & Wh & _ & Sw & _).
rewrite Ws in Wh;injection Wh as <-.
destruct(Y2N start b 0 M(Yad _ _ _ D)U P Rb(N.le_0_l _))as(before & Rbefore & ToB & BeB & _).
destruct(Y3i input ctxt s0 k 0 D U P before Rbefore(N.le_0_l _))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(Yal8 input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB)as Room.
pose proof(Yap5 Yk9 sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root)as Band.
destruct(YbCJ input ctxt s0 k b sys z 0 bs pl rows n bo arr cell(be+n2w 32)%w rv
D Rb Pl Entry Root U P(N.le_0_l _)Body Cat Sw Low Band Room
(fun j=>Yap6 Yk9 sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root))
as(Early & Join & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(YyQ b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(YaWp input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body(N.le_0_l _)U P Low Early Join C)as(Final & _).
exact(YyQ z(set_locals(locals b)z)bo arr pl rows n bs cell
(YP _ _ _ _ Body Ms)eq_refl Final).
Qed.
End Qa5Q.

Module QbnS.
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
Import Qbe QDM QhC Qb9 QbOS QVU QT QU Qan Qaj Qhk QvG QQ QbZ Qbp Qab Qai QJ Qac Qaa QN QG Qaz.
Import Qa8H.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import alignment.

Theorem YbEK input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n YF<=w2n bs ->w2n bs<=w2n(YE bs) ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Yb4 en bs tx msg fence first key ->Ya en(strlit "addr")key ->
YdG z bs pl rows n bo arr tx log builder msg fence first /\
Yb1 en z bs tx msg fence first /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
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

lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Out.
assert(Ez:Yl z=Yl last)by(rewrite <-Out;reflexivity).
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

pose proof(Yn _ _ _ _ _ _ At0 At)as Site.
pose proof(Yfh en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 en x bs tx msg fence first key(Ya1 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YkJ x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx & Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
pose proof(YeGy input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Floor Order Index Tx Bl Arg B)as Post.
pose proof(YaKe input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Site U P B ltac:(lia)Floor key Tx Bl Arg(proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split;[apply(Yfh last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(Yh2 y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(Ya1 en x _ _ _ _ _ eq_refl X R))as Ry.
exact(Ya1 last z _ _ _ _ _ Ez X(YSi y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(YbHt x y sp _ Me Sp B).
Qed.
End QbnS.

Module QbuC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPq Qcp QT Qah QaU Qba Qjk Qbk Qcs Qdc Qaf QJ QiO QN QG Qmv QhV.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if Yd6 p then[]else
match p with
| Seq a b|If _ a b=>preceding_calls a++preceding_calls b
| While _ b|Dec _ _ _ b=>preceding_calls b
| DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YbbR f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry Yd6 witness_read_suffix before_name)(functions guestAst)=true /\
Ye0 Yd6 witness_read_suffix before_name QG.entry_call=true /\
Ye0 Yd6 witness_read_suffix before_name(Yh guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key YaD YsQ Yec=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qah.entry_ok forallb.

Theorem YbpR input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_ws_storage_root_of)s ->
Ya12 s YaD 64.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(Yc9 Yd6 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBP input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(YN _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QbuC.

Module Qcv8.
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
Import QbP Qcaw Qbdu QcA QT Qa2 Qau QTI Qan QdK Qaj Qdw QfE QQ Qcs Qab Qai QhJ Qaf Qao QJ Qcm QNg QN QG QakR Qad Qae.

Import QbjN QbuC Qbdv Qa07 Qaqv Qaia Ql2 QaG QaiY QFC Qsb Qj9 QkW Qaa Qac Qap QsK QU QbZ QfY Qbv QPq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem Yiqz input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YG ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(YgC o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(YgC o s x ev rec Ex I)as Ix.
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Sp & Floor & Cap).
assert(Iy:qbb o ev rec y).
{ refine(YBb o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold Ywm,frame_keys in *;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(YazT x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(YgC o y a ev rec Ea Iy)as Ia.
apply(YgC o b t ev rec Et).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YbpR input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
refine(YBb o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name Yb9I \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold Yb9I;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbD _ _(@Yms _ name)root_read(All name InK)a b _(proj1 Ma)Read).
+ rewrite Spa;exact(Ye9G a b sp q Ma Spa Read).
- intros addr Hi;refine(Yc64 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
Qed.
End Qcv8.

Module Qcb5.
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
Import QbL QDj QaV9 QYd QbJ7 QWp QarQ QctR Qvg Qas QT QU Qau Qan Qap Qaj QaD QQ Qa6 Qc2 Qab Qai QL2 QJ Qag Qe4 Qaa QmP QaR QN QkW QoD QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qcau QaG QfY Qnu QPl QdL Qnq QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem Ye0s input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock z ->w2n YF<=w2n bs ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
YeR en tx 8 20 target ->YeR en bs 72 20 target ->
Ya en(strlit "addr")target ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
Yak z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_get_account)en)as Visit.
destruct(Yahb input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite Yvf in Visit,Run,Root.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc2.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).

pose proof(Ya4 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
pose proof(proj1(Yc5X input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target
(Ynf en e _ _ _ _ eq_refl Tk)
(Ynf en e _ _ _ _ eq_refl Bk)K
(Ycd en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(YclU start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret
M0(Qau.Yad _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop & Out).
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(Yqk y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge
(YHe y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ysq y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Qcb5.

Module QaRi.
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
Import Qi7 QdV QbL QaB QT QU Qm7 Qap QTN Qap0 QFC Qbu Qaj QaiY QZh Qsb QpV QQ QbZ Qbp Q8H QKg Qc2 Qab Qai Qaf Qao QL2 QJ QfY Qac Qbs Qgh Qnu Qaa QaG QN QkW QoD Ql2 QG QaO Qam QacX Qach.

Import QbuB QXQ QsK QaaD Qj9 QaK Qa3 Qis QaV Qbv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaQI Qcv8 Qcb5 Qa07 QeV Qe4 QbZ QfY Qaa Qnu Qan QaG QU Qsb.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n YF<=w2n bs /\
Yak en bs pl rows n bo arr tx log builder msg fence first /\
YeR en tx 8 20 target /\YeR en bs 72 20 target /\
Ya en(strlit "addr")target.

Theorem Ydrp input ctxt s0 k(en z o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Sponge & RM & Tk & Bk & Addr)I.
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
pose proof(Ycd en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(Ynf en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Ye0s input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(Ynf en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeK en ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
pose proof(Ya7T input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YgC o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
apply(YgC o last z ev rec Frame).
pose proof(Ya4 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yiqz input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key
(Ycd mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YgC o mid x ev rec eq_refl Im)).
Qed.

Lemma YeoD input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "account_deployable")args ->
YRN(before_mark mark body)h(strlit "account_deployable")deploy_seed ->
Yha(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Ydrp input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(YoF o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QaRi.

Module QbeX.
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
Import Qa8H QjC Qbe QT Qwa QqB QU Qm7 QaK Qap Qap0 QFC QqC Qbu Qaj QaiY QZh Qj9 Qsb QpV QsK QQ QbZ Qbp Qab Qai Qao QJ Qbv Qaa QUA QaG QN Qatj QkW QG Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.


Import QbuB QXQ Qis Qa3 QaQI QaRi Qan QaV9 QaR Qhk Qnu.
Import alignment.
Theorem Ygc8 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YFw true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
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
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(YbHt x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YcxG input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Y3F en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Y3F en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(YoF o last _ ev rec eq_refl(YBb o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YeoE input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args ->
YRN(before_mark mark body)h(strlit "is_account_alive")Y4d ->
Yha(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Ygc8 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


Definition YgxL(s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,
w2n YF<=w2n bs /\YdG s bs pl rows n bo arr tx log builder msg fence first /\
YZ s bs tx msg fence first owns /\owns addr 24 /\aligned 3 addr /\Ya s(strlit "addr")addr.

Lemma YeOh s:YgxL s ->deploy_seed s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & owns & Floor & (RM & Cache & Read) & Own & Room & Al & Addr).
destruct(YST s bs tx msg fence first addr(ex_intro _ owns(conj Own Room))Al Read)as(Tk & Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.

Lemma Yiqw s:deploy_seed s ->Y4d s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & _ & RM & Tk & _ & Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End QbeX.

Module QbDJ.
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
Import QaA QhC QaV2 QaNl QaCK Qbb QON QarE Qcq QY QT QU Qqa Qoi QQ QXX QbW Qar2 QDl QS6 Qmy QF6 Qayq Qbf QaG QaR QN Qaq Qar Ql2 QaO Qad Qbm QaT Qcd.
Open Scope N_scope.

Local Abbreviation setter := (Yh guestFn_htab_set).

Local Opaque evaluate Yi guestAst.

 
Lemma YcjN {F}(x:state 64 F)bs tx msg fence first ca hp row:
let spec:=Build_record_table 152 20 24 4 in
Yb4 x bs tx msg fence first ca ->
Yj x msg 152=panSem.Word(Yv row) ->
Yo x hp ->Ybb x hp row ->YHW hp row ca.
Proof.
intros spec(Al & _ & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & Group & _ & Bounds) & Own)
Slot H Ready.
pose proof(Yc7 x hp top H Ptr)as Eq;subst top.
destruct(Ybg x msg message_access_rows warm spec T(or_introl eq_refl))as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(Ya6 x hp hp row actual Ready R);
pose proof(proj2 Field)as B;change(Yj x msg 152=panSem.Word(Yv actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
change(Yas row=20)in Bytes.
refine(YazE hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem YdSl {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YHW hp r key ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
YagJ s t tx hp /\exists top,Yo t top /\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(Yc7 s hp h0 H Ptr)as E;subst h0.
destruct(Yden s msg r Slot)as(spec & Member & AtSlot).
destruct(Ybg s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya6 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(YjU s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:YagJ s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YUJ off I)as(specQ & InSpec & Mut & E);subst off.
destruct(Ybg s tx tx_rows fresh specQ Tx InSpec)as(preR & row & postR & Parts & (Sq & _)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya6 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yv r<>Yv q)by(intro Bad;exact(YadE(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(Yoy s t hp ret M H A Max Run)as(_ & top & P & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Next:exists arrays,YcS t top owns(front++Ydt r arrays::post) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ destruct(Y8U s t hp r key value ret Row H A Max Q M ArgD Key Val Run)
as[Same|(ns & ord & stop & Ps & _ & Grown)].
- exists(table_arrays_at r);replace(Ydt r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(Yqf _ _ _ _ Same(proj1 Span))as New.
exact(Ydkx s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yc7 t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdRo s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays & Group & W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,fresh,(pre++Ydt r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(YSN t msg _ pre r post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*
replace((old++fresh)++(pre++Ydt r arrays::post))with(front++Ydt r arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbDJ.

Module QaiJ.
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
Import QZy QaA QaB QUL QhC Qb9 QfR QY QT QU QbDJ QmD Qap Qhk QaI QvG QQ Qgr QOR Qbq Qac Qbs QaR QN Qar Qaz QaO QcZ Qhz Qad Qcd Q7j Q0n.
Import Qkh QeD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma Y92 {F}(s t:state 64 F)child tab key:
mapped s ->Ya s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->evaluate(Ys4,s)=(None,t) ->
exists setter_entry fin rv,
Yl setter_entry=Yl s /\Yl t=Yl fin /\locals t=locals s /\
Ya setter_entry(strlit "t")tab /\Ya setter_entry(strlit "key")key /\
Ya setter_entry(strlit "value")(n2w 1) /\
evaluate(Yh guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D & Slot)Run.
destruct(YcW s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaB warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem Y5h {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ys4,s)=(None,t) ->
locals t=locals s /\Yb4 t bs tx msg fence first ca /\
YdG t bs pl rows n bo arr tx log builder msg fence first /\
YeG s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _).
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
assert(Pass:YeG s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(YhY en bs tx msg fence first O X Rm
(Ya1 s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(YgR fin t bs tx msg fence first Both Exit _).
refine(proj1(YdSl en fin bs tx msg fence first r hp ca(n2w 1)rv Both _ _ _
Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(YQl s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y & Rt & Inc).
refine(Yfh fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit(conj _(conj _ _))).
+ exact(Yd8 fin bs tx msg fence first O Y
(YgR t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+ exact(Yb9S en fin bs pl rows n bo arr tx log builder msg fence first
(YE bs)warm_fields(Build_record_table 152 20 24 4) (Yv r)ca(n2w 1)rv
Rm Cache(or_introl eq_refl)eq_refl SlotE Me Tab Key V SetCall).
+ exact(YcFn en fin bs pl rows n bo arr tx log builder msg fence first
(Yv r)ca(n2w 1)rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End QaiJ.

Module QacO.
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
Import QXp QaA QbL QaB QY QT QU Qke QcK Qap Qbu QaiY Qj9 Qsb QsK QQ Qbq QjK Qao Qac QbA Qis Qbs QxQ Qi8 QaG QN QkW Qar Qa3 QaO QcZ Qhz Qad Qbm Q7j Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Theorem YlKA {F}(s t o:state 64 F)ev rec r hp addr ret:
YG ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yv r) ->
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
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
pose proof(YJ9 en fin hp r addr(n2w 1)rv(YGK s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YUD en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YBb o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
exact(YgC o fin t ev rec FrT(conj Bf Pf)).
Qed.

Definition YamA(s:S)ev:=exists hp r,
Yj s ev 168=Word(Yv r) /\ Ybb s hp r /\
Yo s hp /\ w2n hp<=w2n Yy.

Lemma YbW8(s:S)ev bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yj s ev 168=Yj s msg 152 ->YamA s ev.
Proof.
intros(hp & old & fresh & warm & Hp & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _)Link.
destruct(Ybg s msg message_access_rows warm(Build_record_table 152 20 24 4)
Warm(or_introl eq_refl))as(pre & r & post & -> & (_ & Cell) & _).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine(proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.

Definition YUb:=match before_mark gc_m2 Ygs with Seq _ b=>b|_=>panLang.Skip end.

Lemma YdpZ(s o:S)ev rec site args:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YamA s ev ->
YJ site(strlit "warm_address")args ->
Yha(before_mark gc_m2 Ygs)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp & row & Cell & Ready & Hp & Lim)Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YUb)s site x)in Route.
assert(E:x=s).
{ destruct(Yew _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1(proj1 Ix))as Ex.
destruct(YeK s ev rec Ex)as(sp & _ & Low & High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YlKA en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell
(YGK s en hp row eq_refl Ready)Hp Lim Addr(YoF o s en ev rec eq_refl Ix)Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body).
Qed.
End QacO.

Module QajZ.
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
Import QbL QUL QhC Qb9 QY QT QU Qke QbeX QaQI QaiJ QacO QmD Qan QcK Qap Qbu QaE Qhk QvG QsK QQ Qab QXQ Qbq QjK QJ Qac QbA Qi8 QN Qa3 Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Import Qa6 QeD.
Definition YaAw(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
YG ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152 /\Yjr s msg 152 /\
Ya s(strlit "contract_address")ca /\Yb4 s bs tx msg fence first ca /\
YdG s bs pl rows n bo arr tx log builder msg fence first /\w2n YF<=w2n bs /\Yah bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender.

Definition YcFp(t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,
w2n YF<=w2n bs /\YdG t bs pl rows n bo arr tx log builder msg fence first /\
Yb4 t bs tx msg fence first ca /\Ya t(strlit "contract_address")ca /\
w2n bs<=w2n(YE bs) /\exists ev,YG ev /\YD t ev.

Lemma Yfih(s t:S)ev:mapped s ->YaAw s ev ->
evaluate(Ys4,s)=(None,t) ->YcFp t.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & _)Run.
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold Ya;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(Y92 s t ev(Y8(memory s)ev 168)ca M K Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YD;rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
Qed.

Lemma Yfig(s:S)f p ls rt expected:
mapped s ->YcFp s ->
FLOOKUP Yi f=Some([(strlit "addr",One)],(expected,One)) ->
QJ.entry_call s f QUL.Ynr p ls rt ->
YgxL(set_locals ls(dec_clock s)).
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & _)Fn(vs & Args & Look & _).
rewrite(proj1 M)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & _).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s)).
destruct(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)
as(Al & _ & X & R & Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(conj R(conj Own(conj Al Addr))))).
Qed.

Definition Y9H:=match YUb with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Lemma YbWX(s:S)ev:
mapped s ->YaAw s ev ->
YRN(before_mark gc_m2 Ygs)s(strlit "is_account_alive")Y4d.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(u & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)u site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & z & _ & _ & _ & _ & Rest)].
+ pose proof(proj2 Here)as Eq;subst args.
apply Yiqw;apply YeOh.
exact(Yfig u(strlit "is_account_alive")p ls rt(Yh guestFn_is_account_alive)Mx(Yfih s u ev M Seed Warm)
ltac:(vm_compute;reflexivity)Enter).
+ exfalso;exact(Yg5 _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End QajZ.

Module Qclb.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qpd QaRR Qcj QbA QZ QcK QY QnA QmD Qar Qjh Qazm Qhk.

Lemma YdWU {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Yjr s msg 152 /\Yjr s msg 160.
Proof.
intros(_ & _ & _ & (L & H) & a & b & RM & (floor & Rows) & _).
split;intros hp Ptr;
destruct(Yxf s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)
as(A & B & _ & _ & Ra & Rb & _).
- exists a;split;[rewrite A,L;apply Ybo|exact Ra].
- exists b;split;[rewrite B,H;apply Ybo|exact Rb].
Qed.

Lemma YdWT {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
YG ev ->w2n rec<=w2n ev ->
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Y7 t ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
(forall off,off=152 \/off=160 ->Yj t msg off=Yj s msg off) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
YbW t msg 152 ->YbW t msg 160 ->
YfD t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap(_ & (fp & sp & Fp & Sp & Bound) & St & (L & H) & _)Arena Keys Hi Slots RM W1 W2.
assert(Links:Ybf t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold Ybf,Y8 in *;unfold Yj in Slots.
split;rewrite Hi by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(Yalv s t ev rec(w2n rec)Fe Gap Keys Hi St)
(conj Links(Ya1l t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End Qclb.

Module Qcv9.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qpd QaRR Qcj QbA QZ QcK QY QnA QmD Qar Qjh Qazm Qhk.


Import Qclb QcgY QcsE QUA QbF1.

Local Abbreviation gc:=(Yh guestFn_get_code).

Theorem Ygbp input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start gc en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec<=w2n ev ->Yah bs tx ->
YfD en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
YfD z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap(Lo & Hi)Live(RM & Cache & Ix)Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _ & Links & a & b & _ & (floor & Rows) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Bot & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(Ya8Z en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->Yj z msg off=Yj en msg off).
{ pose proof RM as(h & old & fresh & warm & _ & _ & Limit & _ & _ & Fence & End & First & _).
intros off I;unfold Yj;apply(YdUa en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);
rewrite Yq by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Limit;lia);lia. }
destruct(YdT7 en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b
Men RM Sk Lo Hi Fe Rows Links Run)as(next & A & B & _ & _ & Ra & Rb & _).
pose proof(proj1(YdUb en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(YdWT en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(Yae7 input ctxt s0 k lower en z gc _ D U P At YiVk YiVj Run Logic.I Low Arena)
(YfE6 en z _(proj1 Men)Run)High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,Ybo,<- (proj1 Links);unfold Y8;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,Ybo,<- (proj2 Links);unfold Y8;rewrite High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End Qcv9.

Module QdFB.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qpd QaRR Qcj QbA QZ QcK QY QnA QmD Qar Qjh Qazm Qhk.


Import Qclb QbTu QTN QaCo Qad.
Local Abbreviation ga:=(Yh guestFn_get_account).

Theorem YjeA input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start ga en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec<=w2n ev ->w2n YF<=w2n bs ->
YfD en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")key ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
YfD z ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
YdG z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live(RM & Cache & Ix)Ka HighKey Fit.
pose proof Live as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Lo & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(YfL en bs tx key Ix(or_introl(conj HighKey Fit)))as(Kp & _).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(Y1a input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Run _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }

assert(Pin:YnO en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(YdWU en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(YbZT en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P RM Ka(or_introl(or_intror(conj HighKey Fit)))Floor Run Low Pin)as(Rz & (Cz & Iz & A & B) & Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(YdWT en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(Yae7 input ctxt s0 k lower en z ga _ D U P At YcRK YcRJ Run Logic.I Low Arena)
Gk High Slots Rz _ _).
all:destruct Rz as(h & old & fresh & warm & Ptr & _);exists h;auto.
Qed.
End QdFB.

Module QaE9.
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
Import Qaz QT QN QQ Qap QaG Qaw Qae QqC QqB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QZh Qj9 QaiY QFC Qa2 Qj6 QaQ0 QkW QjC Qwa.

Import SourceSemantics.
Import QblU Qsb QsK QG Qai Qan QeR Qa6 QU Qhk Qaj Qab Qaa QJ QjY Qac QfY Qi7 QbZ QaLU Qam Qape Qgh QKZ.


Import Qcv9 QdFB QvG Qpd Qag.
Theorem Yb1q input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YG ev ->w2n rec<=w2n ev ->YfD ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YfD ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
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

let T:=constr:(fun u:state 64 HostMemory.HostMemory=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in
assert(Same:forall x y,Yl y=Yl x -> T x -> T y)
by(intros x y E;exact(Ynw x y ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(YjeA input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap Sponge(Same ex en eq_refl Ix)
(Yfh ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)eq_refl High Fit)as(Iz & Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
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

pose proof(Yfh z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.


pose proof(Ya4 _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(Ygbp input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In2)U P Body2 ltac:(lia)Fe Gap Order(Same z en2 eq_refl Iz)Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
exact(Same u2 last2(Yjk _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End QaE9.

Module QayC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.




Example price_setup_route op:(op=244 \/op=250) ->
route_to price_site price_leaf YZ3(Yn0 op)=Some(YcGU op).
Proof. intros[->| ->];reflexivity. Qed.
End QayC.

Module Qawv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QXl Qax QQ Qamd Qao QJ QkZ QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Import Qab QU QH1 ReachKey QWx QjR Qpd QK6 Qau1 QsK Qag Qac Qap Qae Qaa Qaf.

Import Qan0 Qbe Qahc QCe QCS QbV.
Definition YcO4 f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition YaSC f:=YcO4 f ||bool_decide(f=strlit "calculate_delegation_cost").

Example early_warm_check op:(op=244 \/op=250) ->
rrk_check wcall wcx(wlf op)YaSC(Ygx op)(Yn0 op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.


Example early_price_check op:(op=244 \/op=250) ->
rrk_check Qan0.price_site Qan0.Ybwi(wlf op)YaSC(Ygx op)(Yn0 op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Theorem Yiy0 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,YcO4 f=true ->YJ site f args ->Ybx0(Yn0 op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold YcO4 in Check;apply orb_true_iff in Check as[Effect|Pure].
+ apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(YiVe op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+ intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs & A & Look & _);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbP 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(Ynw x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem YbqS {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,YJ site(strlit "calculate_delegation_cost")args ->
Yaw4(Yn0 op)s P(Ygx op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->Ya s(Ygx op)(ev+n2w 240)%w ->
forall mark allow,forallb(YaE mark allow)(functions guestAst)=true ->
rrk_check mark allow(wlf op)YaSC(Ygx op)(Yn0 op)=true ->
forall site t,reached(Yn0 op)s site t ->mark site=true ->P t /\Ya t(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yiy0 op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(Yn0 op)s q x ->P x ->Ya x(Ygx op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(Ygv0 op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply YbaV in L;subst q.
exact(YdJs x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,YaSC f=true ->YJ site' f args ->
Yaw4(Yn0 op)s P(Ygx op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold YaSC in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YbO0 mark allow(wlf op)YaSC(Ygx op)(Yn0 op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(Yn0 op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt & Kt).
exact(conj Pt Kt).
Qed.
End Qawv.

Module QSQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QsK QaN.

Import Qar3 Qawv QWx.
 
Definition YrM {F} main(start:state 64 F)(P:state 64 F->Prop):=
forall site x args ls rt,reached main start site x ->YJ site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args Yiu ls rt ->
let en:=set_locals ls(dec_clock x)in P en ->
forall pc l sh v y,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.

Lemma YclH {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM(Yn0 op)s P ->
forall site args,YJ site(strlit "calculate_delegation_cost")args ->
Yaw4(Yn0 op)s P(Ygx op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in *.
assert(Pen:P en)by(exact(Ynw x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs & _ & L & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YaUD en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.

Lemma Yiy5 op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->
mapped start ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM main start P ->
reached main start(price_and_warm name(Yagz op))s ->P s ->
reached(price_and_warm name(Yagz op))s delegated_warm x ->
exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(Yako _ _ _ _(proj1(YauH op Op)) (Ms:mapped en)Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(Ya3E en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(Yioi op mid x rv ev Op(YP _ _ _ _ Call Ms)(YTC z mid ev rv eq_refl Placed)_ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma Yiy6 input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=244 \/op=250) ->mapped s ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(Ygx op)(ev+n2w 240)%w ->
YrM(Yn0 op)z P ->
reached(Yn0 op)z(YcGU op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Ygx op)]Yiu ls rt ->
reached QG.entry_call start Yiu(set_locals ls(dec_clock s))) ->
reached(YcGU op)s site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
YN4(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YcGU,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yako _ _ _ _(proj1(YauH op Op)) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
exact(YbGZ en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.


pose proof(YaH _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(Ya3E en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YaUD en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(YcWD input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(YiNN op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YP _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yh2 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YTC y mid ev rv eq_refl Placed)(YaJt y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QSQ.

Module Q5G.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Example paid_shapes op:(op=241 \/op=242) ->
forallb(YaE(YalO op)outside_price)(functions guestAst)=true /\
excludes_site(YalO op)outside_price(Yey op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma YPA input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.

assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed & Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(Ygx op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[YalO]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(Yaxf op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_ & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YMU x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs & Args & Look & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws & Arg & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in *.
exact(Yb1q input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(Ynw en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yh2 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End Q5G.

Module QbPx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Definition YbGo bs pl rows n bo arr tx log builder msg fence first(en:S):=
YdG en bs pl rows n bo arr tx log builder msg fence first /\
exists key,Ya en(strlit "addr")key /\YdQ en bs tx key.
Lemma YcPK(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n YF<=w2n bs ->Yah bs tx ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
Ya x name key ->YdQ x bs tx key ->
QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key(vs & Args & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with |-YbGo _ _ _ _ _ _ _ _ _ _ _ _ ?en =>
split;[exact(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];
exists key;exact(conj eq_refl(YCQ x en _ _ _ Key eq_refl eq_refl eq_refl))end.
Qed.
Lemma YiD8 op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YfD mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG mid bs pl rows n bo arr tx log builder msg fence first ->
Yabg mid ev val ->YasA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply YaS. }
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YP _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yako _ _ _ _(proj1(proj2(Yaa7 op Op)))Mu R Mark)as(-> & ->).
destruct(Yb6V g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(Ynw mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yh2 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(YaJt mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YTC mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
destruct(proj2(proj2(Yaa7 op Op)))as(rest & Eq);rewrite Eq in Here;destruct Here as(_ & <-).
refine(YcPK u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma YiEs input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(Ygx op)(ev+n2w 240)%w ->
YrM(Yey op)z P ->
reached(Yey op)z(YaCU op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Ygx op)]Yiu ls rt ->
reached QG.entry_call start Yiu(set_locals ls(dec_clock s))) ->
reached(YaCU op)s site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YaCU,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yako _ _ _ _(proj1(YauH 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
exact(YcPK en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.


pose proof(YaH _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(Ya3E en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YaUD en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(YcWD input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(YiD8 op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YP _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yh2 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YTC y mid ev rv eq_refl Placed)(YaJt y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YiEk input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(Yey op)e site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e x site(proj1 M)At Mark)as(s & Price & Tail).
destruct(Yaxf op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(YiEs input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgN YbU _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Ygx op)]Reach Price(conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ l ty Call Enter)).
Qed.
End QbPx.

Module Q8P.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Import Qad QdO Qbf QaZQ QaF QaJ QTs Q3J Qafe Qbw QbU Qp1 Qbe QCS.
Definition YbPC {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
YdG x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>YbPC x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yg4c(x y:state 64 F):Yl y=Yl x ->P x ->P y.
Proof.
intros E(V & I);split;[rewrite(f_equal(@globals _ _)E:globals y=globals x);exact V|exact(Yfh x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma YEf(s t:state 64 F):P s ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V & Rt & Cache & Idx)Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
assert(Hp:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YcgS s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:YG ev.
Lemma YdWh a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yg4p x y a e:YuS[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YEf x y I);try assumption;try solve[rewrite(proj2(Ybi _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
apply(YdWh addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yk6z x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->P x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(en:=set_locals ls(dec_clock x))in *.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YbkW en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
apply(YEf x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:YeI(Yh guestFn_charge_gas)en addr).
{ apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 M)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i In;apply(YdWh addr i Low);cbn in In;intuition lia. }
exact(YgH(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QTs.charge_lookup Found)as ->.
pose proof(YaF8 en y _(proj1 M)Run)as G.
apply(YEf x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A & K & W).
apply(YF7 en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(YdWh addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End Q8P.

Module QFb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qkh Qaf6 QY QT QZ Qap QaJ QaF QbV Qbw QTs QQ Q8P Q3J QJ Qag QaG QmP QaR QN Qafe QdO Qad Qam QaT QbU Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

 
Definition Y57 {F}(s t:state 64 F) (ev:word 64):=
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma YQL {F}(s t:state 64 F)ev:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Y57 s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma Yaa1 {F}(s t u:state 64 F)ev:
Y57 s t ev ->Y57 t u ev ->Y57 s u ev.
Proof.
intros(D & B & K & W)(D' & B' & K' & W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem Ycua {F}(s t:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros(hp & old & fresh & warm & Hp & Al & Lim & O1 & O2 & O3 & O4 & O5 & Bs & Ts & Rb & Rt & Rm & G & Nd & Own)Dom Be Keys Keep.
assert(SS:w2n Yy=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yo;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf35 s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Ycz4 s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Ycz4 s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Ycz4 s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.

Lemma YAN(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Y57 s t ev ->
Yk1 s t ev msg /\YeG s t bs tx msg fence first.
Proof.
intros(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Msg & Fit & _)(D & B & K & W).
split.
- split;[unfold Yj;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(Ycua s t bs tx msg fence first owns R D B K(fun a A=>W a(or_introl A)))|auto].
Qed.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YG ev.
Lemma YbLe a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H]Fit;[apply(YdWh ev Fe a i L);lia|exact(Yab3 ev a i H Fit)]. Qed.
Lemma YgwG(x y:state 64 F)a e:YuS[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->Y57 x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(Ybi _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
apply(YbLe addr i Low);cbn in In;intuition lia.
Qed.
Lemma YdJx(x y:state 64 F)f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Y57 x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(en:=set_locals ls(dec_clock x))in *.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YbkW en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:YeI(Yh guestFn_charge_gas)en addr).
{ apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 M)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i In;apply(YbLe addr i Low);cbn in In;intuition lia. }
exact(YgH(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QTs.charge_lookup Found)as ->.
pose proof(YaF8 en y _(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A & K & W).
apply(YF7 en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(YbLe addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End QFb.

Module QcLd.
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
Import Qa8H QbL QPY QUL QhC QRK Qb9 QT QU QbnS QajZ QZ QaE QvG QQ QFb Q8P Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Lemma Yfpb input ctxt s0 k lower(s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YcFp s ->
QJ.entry_call s(strlit "is_account_alive")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
YcFp(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & Order & ev & Fr & Ev) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YbEK input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor Order(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & _).
pose proof(Yb2 en z bs tx msg fence first ca Pass
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(Yfh z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb2 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order _))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(YD z ev);unfold YD.
rewrite(Y3F en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
Qed.

Lemma Yf2U(s t:S)ev:
YcFp s ->YD s ev ->gas_step s t ev ->YXG s t ->YcFp t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & Order & child & Fr & Ev)Act(G & D & B & W)Names.
unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(YQl s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold YD;rewrite G;exact Act].
Qed.
End QcLd.

Module Qbxo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QUL QRK QajZ QaE QQ Qbp QjK Qao Qi8 QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition YckZ ev(p:prog 64):=forall(s x:S)site args,
mapped s ->YD s ev ->lreach p s site x ->YJ site(strlit "account_deployable")args ->
gas_step s x ev /\YXG s x /\args=QUL.Ynr.

Lemma YenI ev k sh e q:~Yam2 k ->YckZ ev q ->YckZ ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(Yl1 _ _ _ _ _ _ _ Route)as[[-> _]|(v & _ & _ & Rest)];[contradiction|].
destruct(Q(set_var k v s)x site args M Act Rest Here)as(G & L & A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma YfNW ev p q:Yam3 ev p ->hasc(strlit "account_deployable")p=false ->
YckZ ev q ->YckZ ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(u & Run & Rest)]];[contradiction| |].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act(or_introl eq_refl)Run)as(G & Loc).
assert(Au:YD u ev)by(unfold YD;rewrite(proj1 G);exact Act).
destruct(Q u x site args(YP _ _ _ _ Run M)Au Rest Here)as(H & L & E).
exact(conj(YcnQ _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.

Theorem Ya3H ev:YckZ ev Y9H.
Proof.
apply YenI;[unfold Yam2;intros[H|H];discriminate H|].
apply YfNW.
- apply gas_if,Ydxn;[apply Ydxk;unfold Yam2;intros[H|H];discriminate H|apply Ydxl].
- vm_compute;reflexivity.
- apply YenI;[unfold Yam2;intros[H|H];discriminate H|].
apply YenI;[unfold Yam2;intros[H|H];discriminate H|].
apply YfNW;[apply Ybr5;vm_compute;reflexivity|vm_compute;reflexivity|].
change(YckZ ev(DecCall(strlit "deployable")One(strlit "account_deployable")QUL.Ynr panLang.Skip)).
intros s x site args M Act Route Here.
destruct(Yhi _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b & l & ty & val & z & _ & _ & _ & _ & Rest)].
+ split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold YXG;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+ exfalso;exact(Yg5 _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End Qbxo.

Module QbnT.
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
Import QaKI QUL QT QcLd Qke QaRi QbeX QaQI Qbxo QajZ QacO QaK Qbu QQ QbZ Qab Qai QjK QJ Qi8 Qaa QN Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Lemma YcjV input ctxt s0 k lower(a u s:S)ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Ygs s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped s ->YaAw s ev ->
YRN(before_mark gc_m2 Ygs)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & z & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite Y9y,Yae2 in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yfpb input ctxt s0 k lower w z b l ty val D U P
(Yn _ _ _ _ _ _ Site Hit)(YP _ _ _ _ Warm M)
(Yfih s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in *.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & child & _ & Active).
assert(Mq:mapped q)by exact(YP _ _ _ _ Call(YP _ _ _ _ Warm M)).
destruct(Ya3H child q x site args Mq Active Rest Here)as(G & Names & ->).
apply YeOh.
exact(Yfig x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)
Mx(Yf2U q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QbnT.

Module Q3P.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qma QaA Qahe Qkh QyJ Q8v Qaf6 QaE4 QeD Qb3A Qbua QR9 Qadi Qbb QY QT QU QZ Qap QaE Qhk QaI QsK QQ Qgf Qa9 Qab QXQ Qbn Qao QJ Qac Qag QbW QUA Qaf3 QaG QN Qar QaO Qad Qbm QaT Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YazL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
YdG s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->YdQ s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->Yas q=20 ->Y5y hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybg s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaC])old YaC b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yee s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I & O)E D B;exact(conj(Yh2 s t bs pl rows n bo arr tx log builder msg fence first I E D B)(YaHD s t bs msg E O)).
Qed.

Lemma Ya7V(s:S):ga_rt s ->Y4d s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & R & K & A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.

Lemma YKb op(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:
YG ev ->Yl h=Yl s ->
Yak s bs pl rows n bo arr tx log buf msg fence first ->
Ycx bs tx msg fence first s ev ->(op=241 ->Yk1 s pre ev msg) ->
(forall pm addr,Yj s ev 112=panSem.Word pm ->Yj s pm 32=panSem.Word addr ->Ycv bs tx msg fence first s addr ->Ycv bs tx msg fence first pre addr) ->
exists pm addr,Yj h ev 112=panSem.Word pm /\ YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\ (op=241 ->Yj pre pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first pre addr.
Proof.
intros(Lo & Hi & _)E Tables(pm & addr & Ptr & Field & Key & Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->Yj pre pm 32=Yj s pm 32).
{ intro Call;destruct(Cells Call)as(Low & High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yj in *;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _(conj Field(conj(fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Msg & Fit & _).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply Yab3;lia|right;lia].
Qed.

Lemma YaRB op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm /\ YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
exists addr,Ycv bs tx msg fence first x addr /\Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here(vs & Av & Look & _)Ix(pm & addr & Ptr & Safe & Old & New & Key).
pose proof(binding_spine_path sender_site Yalh sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YdV5 h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site(Yey op)=Some args).
{ rewrite(Ycgy _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YRW]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold YRW in Av;cbn[eval]in Av;rewrite(Ybc _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
specialize(New eq_refl);unfold Yj in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
Lemma Ya9l op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm /\ YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->Y4d(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(YaRB op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YPP x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End Q3P.

Module Qclc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY QT Qy3 QZ Qap QbV Qbw QaE Qij QaV QQ QFb QWu QiY QJ QN QeN QbU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst Yi.

Definition creation_cells {F}(x z:state 64 F)ev:=
Y57 x z ev /\Yj z ev 112=Yj x ev 112.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YG ev.

Lemma YekY i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_pop(x z:state 64 F)args p ls rt rr:
mapped x ->YD x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Qy3.YaX9)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YBw en ev 16 M Fe E ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp v E Read Body)as(G & _ & W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yj;apply W;apply YekY;lia].
+ rewrite G;auto.
+ intros a Low;apply W;apply(YbLe ev Fe a 16 Low);lia.
- pose proof(YNo en z tag ex(proj1 M)Body)as Eq.
split;[exact(YQL x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma creation_charge(x z:state 64 F)args p ls rt rr:
mapped x ->YD x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(Yafp(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YQL x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(YdJx ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in *.
unfold Yj;set(addr:=(ev+n2w 112)%w).
assert(Safe:YeI(Yh guestFn_charge_gas)en addr).
{ apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 M)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i In;apply YekY;cbn in In;intuition lia. }
exact(YgH(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
End Qclc.

Module Qbiy.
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

Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma QLy QaPg QcuQ Qci Qadi Qom QHj Qxl QY QT Qclc Qkb QhS QZ Qap Qbu QaE Qxp QNI QaV QUu QpV QxX QQ Qer QjM Qab QFb Qao QJ Qag QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YcPQ {F}(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba)Enter Body Fl.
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

destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & High & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
- refine(conj D(conj B(conj _ _))).
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply Yab3;lia|apply Yab3;lia].
- unfold Yj;apply High;try(apply(YekY ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YcLY {F}(x y z:state 64 F)ev:
creation_cells x y ev ->creation_cells y z ev ->creation_cells x z ev.
Proof. intros(A & B)(C & D);exact(conj(Yaa1 x y z ev A C)(eq_trans D B)). Qed.

Definition Yd7p f:=Ya5b f ||bool_decide(f=strlit "extend_memory").
Definition Yd7R:=before_mark account_mark(creation_prefix false).
Example account_initial_checked:Yj7(fun _=>false)(effect_function Yd7p 5)Yd7R=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yhvn {F}(start e y:state 64 F)ev rec:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
rjbL e ev rec e ->evaluate(Yd7R,e)=(None,y) ->creation_cells e y ev /\rjbL e ev rec y.
Proof.
intros Cs Root M Fe Gap Ie Run.
set(o:=e).
set(Q:=fun x=>rjbL e ev rec x /\creation_cells e x ev).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E D B(I & L);split;[exact(rjbL_data e x z ev rec E I)|].
apply(YcLY e x z ev L);split;[exact(YQL x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]. }
assert(I0:Q e)by exact(conj Ie(conj(YQL e e ev eq_refl eq_refl eq_refl)eq_refl)).
enough(Post:Q y)by exact(conj(proj2 Post)(proj1 Post)).
refine(Yzp Yd7R e Q T _(Yoq _ _ Q T Yd7p _ M 5)M(fun _=>false)_ _ account_initial_checked e None y(reached_root _ _)I0 Run Logic.I).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(YgN account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)e)At Here)as(q & A & Hq).
destruct(YgN YiY _ _ _ _ _ _ _ _ Root A Hq)as(w & V & Hw).
split;[exact(YEE start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)|].
exact(YcLY e x z ev Len(YcPQ start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)). }
unfold Ya5b in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(YcLY e x z ev Len(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(YcLY e x z ev Len(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros;discriminate.
Qed.

Lemma Ybdn {F}(start e x:state 64 F)ev rec site args:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->
reached(creation_prefix false)e site x ->YJ site(strlit "get_account")args ->
creation_cells e x ev /\YD x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Qadi.binding_spine_path account_mark YbBA YVq _(proj1 Ydgn)e x site(proj1 M)At Site)as Path.
destruct(YfW _ _ _ _ _ Path)as(t & Run & Same).
destruct(Yhvn start e t ev rec C Reach M Fe Gap I Run)as(Fx & ((Sx & _) & _)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- apply(YcLY e t x ev Fx);split.
+ refine(YQL t x ev(eq_sym Same)_ _).
* rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
* rewrite B;exact(QNI.reached_byte_order _ _ _ _ At).
+ unfold Yj;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold YD;rewrite <-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End Qbiy.

Module QaRj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qma QaA Qahe Qkh QyJ Q8v Qaf6 QaE4 QeD Qb3A Qbua QR9 Qadi Qbb QY QT QU QZ Qap QaE Qhk QaI QsK QQ Qgf Qa9 Qab QXQ Qbn Qao QJ Qac Qag QbW QUA Qaf3 QaG QN Qar QaO Qad Qbm QaT Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.


Import Q3P Qbiy Qbgm QLy Q8P QFb QpV QG.

Lemma Yaje(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->
mapped h ->YG ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->Ycx bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->Y4d(set_locals ls(dec_clock x)).
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter.
destruct(Ybdn start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(D & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKb 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Yk7 bs tx msg fence first h x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(YaQI h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr & Addr & Key).
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YPP x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QaRj.

Module Qa5R.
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
Import QdV QaA Qbb QY QT QU QlY QZ QaI QdL QQ Qac Qmy Qbf QaG QN Qaq Qar QaO Qad Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 

Import QmD QeE Qcd QbW QaOF Qqa Qa4.

Definition YbAZ {F}(s t:state 64 F)msg:=Yjr s msg 152 ->Yjr t msg 152.

Lemma Y2w {F}(s t:state 64 F)msg:
Yl t=Yl s ->YbAZ s t msg.
Proof.
intros Frame L hp Ptr.
destruct(L hp ltac:(change(Yo(Yl s)hp);rewrite <-Frame;exact Ptr))as(r & Cell & Row).
exists r;split.
- exact(eq_trans(f_equal(fun x=>Yj x msg 152)Frame)Cell).
- exact(Yhs s t hp r(f_equal memory Frame)(f_equal memaddrs Frame)(f_equal be Frame)Row).
Qed.

 
Lemma YhnP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->Yj t msg 152=Yj s msg 152 ->
(forall r b len a,List.In r warm ->YV r b len ->YA b len a ->memory t a=memory s a) ->
YbAZ s t msg.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Gr & _)
(top & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ws & G & _)D B Field Keep Init h Ptr.
pose proof(Yc7 t h top Ptr P)as Eq;subst top.
destruct(Init hp H)as(r & S & Tr).
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))
as(pr & q & po & Eq & (_ & Slot) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
change(Yj s msg 152=Word(Yv q))in Slot;rewrite S in Slot;injection Slot as Same.
pose proof(Ya6 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q I))Same)as Id;subst q.
pose proof(Yed s t hp r Tr D B(fun b len a=>Keep r b len a Iq))as Post.
destruct(Ybg _ _ _ _(Build_record_table 152 20 24 4)Ws(or_introl eq_refl))
as(pre & item & rest & E & (_ & Cell) & _).
change(Yj t msg 152=Word(Yv item))in Cell;rewrite Field,S in Cell;injection Cell as Adr.
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;right;rewrite E;apply in_elt).
pose proof(proj1(proj1 G item It))as Ready.
pose proof(Ya6 t hp h r item(proj1 Post)Ready Adr)as Id;subst item.
exists r;exact(conj(eq_trans Field S)(conj Ready(proj2 Post))).
Qed.

Lemma YbA0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbAZ s t msg.
Proof.
intros(h & old & fresh & warm & L)T Ptr D B K.
pose proof(Yc7 s hp h Ptr(proj1 L))as Eq;subst h.
refine(YhnP s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L T D B _ _).
- destruct L as(_ & _ & _ & BT & TF & FM & Top & Fit & _).
unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r b len a I Seg Cell.
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & _).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len G Ir Seg)as Low.
destruct(proj1(proj1 G r Ir))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold YA in Cell;apply K;lia.
Qed.
End Qa5R.

Module QdFC.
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
Import QdV QaA Qbb QY QT QU QlY QZ QaI QdL QQ Qac Qmy Qbf QaG QN Qaq Qar QaO Qad Qbm QaT.
Import Qa5R Qayq Qa4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YaXd {F}(s t:state 64 F)(tx msg:word 64):=
(forall off,off+8<=176 ->Yj t msg off=Yj s msg off) /\YbAZ s t msg.
Lemma YeJp {F}(s t:state 64 F)tx msg:
Yl t=Yl s ->YaXd s t tx msg.
Proof. intros Eq;split;[|exact(Y2w s t msg Eq)]. intros off _;exact(f_equal(fun x=>Yj x msg off)Eq). Qed.
Lemma YdGC {F}(s u t:state 64 F)tx msg:
YaXd s u tx msg ->YaXd u t tx msg ->YaXd s t tx msg.
Proof. intros(A & L)(B & R);split;[|exact(fun H=>R(L H))]. intros off I;exact(eq_trans(B off I)(A off I)). Qed.
Lemma YgoY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YaXd s t tx msg.
Proof.
intros R0 R1 H0 D B K;split;[revert R0 R1 H0 D B K|exact(YbA0 s t bs pl rows n bo arr tx log builder msg fence first hp R0 R1 H0 D B K)].
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _)R Ptr Dom Byte Keep.

unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
intros off Fit0;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ygo0 {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/
exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh /\Yaj s tx(record_offset spec)(Yv item)) ->
mapped s ->Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "t")(Yv item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
YaXd s t tx msg.
Proof.
intro Layout;pose proof Layout as(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
intros Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|(spec & _ & _ & I & _)];apply in_or_app;left;apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YjU en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)(proj2(proj1 Group item In))b len Ob)Cell). }

assert(Fields:forall off,off+8<=176 ->Yj t msg off=Yj s msg off).
{ intros off Bound;unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Fields|].
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(YhnP s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout Post _ _(Fields 152 ltac:(lia))_).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- intros q b len a Iq Seg Cell.
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
assert(Ne:Yv item<>Yv q).
{ refine(YadE(old++fresh)warm item q ND _ Iq).
destruct Where as[Old|(spec & _ & _ & J & _)];apply in_or_app;auto. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.
Lemma YgoZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset spec)name,s)=(None,t) ->
YaXd s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(Ygo0 s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma YgoX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaXd s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay)Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(Ygo0 s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QdFC.

Module QaY6.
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
Import Qi7 Qwh QdV QaB QhC Qaw7 QJ3 Qbzv QeD QaAE QAs Qb9 QbOS QaOH QVU Qcp Qas QT QU QdFC Qan QW9 Qaj QRr Qg6 Qhk QMX QrT QQ QbZ Qa6 Qsk Qn5 QKg Q0P Qab Qai Qip QJ QaO4 QeR QfY Qac Qnu Qaa Qbf QaG QKO QN QG Qaz QaO Qad Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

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
Import SourceSemantics Parameters.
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
Import Parameters.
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
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).

Definition Ya6p(s t:state 64 F):=RM t /\YaXd s t tx msg.
Lemma YcX6(s t:state 64 F):RM s ->Yl t=Yl s ->Ya6p s t.
Proof. intros R E;exact(conj(proj1(YaQw bs pl rows n bo arr tx log builder msg fence first s t R E))(YeJp s t tx msg E)). Qed.
Lemma YcX7(s u t:state 64 F):Ya6p s u ->Ya6p u t ->Ya6p s t.
Proof. intros(_ & A)(B & C);exact(conj B(YdGC s u t tx msg A C)). Qed.
Lemma YeJA(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ya6p s t.
Proof. intros A B H D E Keep;exact(conj B(YgoY s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma Ygo7 phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
Ya6p s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Ycw0 bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(YgoZ s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key
R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=Ya6p.
Local Abbreviation Move:=YcX6.
Local Abbreviation Join:=YcX7.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma YjGT(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YgoX mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.

Lemma YjGU(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(Ygo7 true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Ygo7 false mark marked key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YjGT marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.

Theorem YhuQ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ya6p bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(Ya6p bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(YcX6 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(YcX7 bs pl rows n bo arr tx log builder msg fence first s u v A
(YcX6 bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(YcX7 bs pl rows n bo arr tx log builder msg fence first s u v A
(YeJA bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(YcX7 bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YjGU bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _
en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(YhW s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(YeJA bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
Theorem Yjwv input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ya6p bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Ya6p bs pl rows n bo arr tx log builder msg fence first).
pose proof(@YcX7 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run(YcX6 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YcX6 bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(YgoZ x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(YgoX x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(YeJA bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem YidY input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->w2n YF<=w2n bs ->
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->YbS s bs tx ->
Yah bs tx ->Ya s(strlit "addr")target ->Yb4 s bs tx msg fence first target ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\YfC t tx buf /\YbS t bs tx /\
Yb1 s t bs tx msg fence first /\YaXd s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YfC u tx buf /\YbS u bs tx /\
Yb1 s u bs tx msg fence first /\YaXd s u tx msg).
change(R t).
refine(YKR input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)
(conj Tables(conj C(conj Idx(conj(fun _ V=>V)(YeJp s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu & Own & Rec).
exact(conj(Ycd u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)
(conj(YiI u v _ _ E Cu)(conj(YdD u v _ _ E Iu)
(conj(fun X H=>Ya1 u v bs tx msg fence first E X(Own X H))
(YdGC s u v tx msg Rec(YeJp u v tx msg E)))))).
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu & Own & Rec)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(YHi u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(YaWJ u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ split;[exact(YaDq u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yxg u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(YdGC s u v tx msg Rec(YgoY u v bs pl rows n bo arr tx log builder msg fence first hp Ru
(YHi u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF)
(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re & Ce & Ie & Own & Rec)OptRun.
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(Qaa.Yn _ _ _ _ _ _ At Reach)as Site.
destruct(YkJ en bs tx msg fence first target(Yb2 s en _ _ _ _ _ _ Own Mode)Ie)as(Tx & Bl).
destruct(YeGy input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Sponge ltac:(unfold Yah in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)
as(Rl & Cl & Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+ intros X H;exact(YaKe input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+ exact(YdGC s en last tx msg Rec(proj2(Yjwv input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YafC input ctxt initial k(c z:S)key lower bs pl rows n bo arr tx log builder msg fence first v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot(Yh guestFn_get_account)c ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
YdG c bs pl rows n bo arr tx log builder msg fence first ->
Ya c(strlit "addr")key ->Ycv bs tx msg fence first c key ->
w2n YF<=w2n bs ->Yah bs tx ->
evaluate(Yh guestFn_get_account,c)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yb1 c z bs tx msg fence first /\
YdG z bs pl rows n bo arr tx log builder msg fence first /\YaXd c z tx msg.
Proof.
intros D boot Into U P Ic Addr Key Floor Order Call Time.
destruct Key as[Key|Created].
2:{ destruct(YidY input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order Addr Created Call)
as(Post & Cache & Ix & Pass & Records).
exact(conj Pass(conj(conj Post(conj Cache Ix))Records)). }
assert(Mode:YdQ c bs tx key).
{ destruct Key as[Low|Hi];[exact(Yog c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R & Cache & Ix).
destruct(YfL c bs tx key Ix Mode)as(Tx0 & Bl0).
split.
{ intros owns X;exact(proj1(YcGz input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R owns X)). }
split;[exact(Yaar input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order Addr Mode Call)|].
exact(proj2(YhuQ input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 Addr R)).
Qed.
End QaY6.

Module QbTU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPl QeD Qb9 QY Qclc Qqa Qan QZ Qap QaE Qhk QaVX QvG Qnq QdL QFb Q8P Qac QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section Live.
Context(ev bs pl rows n bo arr tx log msg fence first:word 64).

Definition YbPD builder(x:S):=
YdG x bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first x ev.

Lemma Yc8T builder(x z:S):
Yl z=Yl x ->YbPD builder x ->YbPD builder z.
Proof.
intros E(I & T).
exact(conj(Yfh x z _ _ _ _ _ _ _ _ _ _ _ _ E I)
(YfS bs tx msg fence first x z ev E T)).
Qed.

Lemma Yk6P builder(x z:S):YD x ev ->YD z ev ->
creation_cells x z ev ->YbPD builder x ->YbPD builder z.
Proof.
intros Ex Ez(Outer & Slot) (Idx & Target).
destruct(YAN x z ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(D & B & Keys & Writes).
exact(conj(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first x z
(conj Ex Idx)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A))))
(YaQM bs tx msg fence first x z ev Pass Cells Slot Target)).
Qed.

Lemma YdWd builder(x z:S)hp stop:
YG ev ->w2n YF<=w2n bs ->
fresh_output x z hp stop ->YbPD builder x ->YbPD builder z.
Proof.
intros Fr Floor Out((RM & Cache & Idx) & Target).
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
- split.
+ exists stop,old,fresh,warm;exact(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+ exact(YdDc x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(YXT x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
refine(YaQM bs tx msg fence first x z ev _ _ _ Target).
+ intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ A=>A)).
+ split.
* pose proof L as(_ & _ & _ & _ & _ & _ & Top & FH & _).
apply Keep;right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* intros a Above;apply High;lia.
+ unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Live.
End QbTU.

Module QbuD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QLy QhC Qbgm QeD Qb9 QT QU Qbiy Qap Qhk QpV QQ QFb Q3P QXQ Q8P Qao QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ya3s(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->
mapped h ->YG ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->Ycx bs tx msg fence first h ev ->
reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
let c:=set_locals ls(dec_clock x)in
exists key,Ya c(strlit "addr")key /\Ycv bs tx msg fence first c key /\YFw true c tx key.
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter c.
destruct(Ybdn start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(D & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKb 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Yk7 bs tx msg fence first h x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(YaQI h x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr & Addr & Key).
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

exists addr;split;[exact Addr|split;[|exact(readable_frame true x c tx addr eq_refl Phase)]].
destruct Key as[A|Created];[left;exact A|right].
exact(Yb2 x c bs tx msg fence first addr(Ya1 x c bs tx msg fence first eq_refl)Created).
Qed.
End QbuD.

Module QbuE.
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
Import Qa61 QcHq QciP Qc0a Qbrv QT QU Qbd Qan Qdw QaL Qee QbY Qat Qfk QN Q7m Qad Qam Qae.

Import Qbub Qbdw Qaxv Qbih QLy QbjO QPl QpV QaiY QFC QsG Qaw Qab Qap QkW QQ QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Definition YgwT(fn:decl 64):Prop:=
forall(e z:S)hp stop ret,
mapped e ->Scratch e ->Yo e stop ->aligned 3 stop ->
w2n hp+24<=w2n stop ->w2n stop<=w2n Yy ->
Ya e(strlit "out")hp ->
evaluate(Yh fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.

Theorem Ya3l:YgwT guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C & _)Layout H _ Room Cap Out Run.
set(frame:=Y4p(YYX hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YgQe e z stop hp Yc3 Yc2
YF ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(YYX hp a)in A;unfold YYX in A;lia)
ltac:(intros a A D;change(YYX hp a)in A;unfold YYX in A;unfold YnM in D;lia)
ltac:(intros a A;reflexivity)Run)as(Keep & Ptr).
split;[exact(Ydg0 e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,YYX hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YF<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold YYX in Keep;change(w2n Yy)with scratchStart in *;intros;apply Keep;lia.
Qed.

Theorem Ya3k:YgwT guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C & _)Layout H _ Room Cap Out Run.
set(frame:=Y4p(YYX hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YfIR e z stop hp Yc3 Yc2
YF ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))
ltac:(intros a A;change(YYX hp a)in A;unfold YYX in A;lia)
ltac:(intros a A D;change(YYX hp a)in A;unfold YYX in A;unfold YnM in D;lia)
ltac:(intros a A;reflexivity)Run)as(Keep & Ptr).
split;[exact(Ydg0 e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,YYX hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YF<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold YYX in Keep;change(w2n Yy)with scratchStart in *;intros;apply Keep;lia.
Qed.

Lemma YbZy {F}(x y o:state 64 F)ev rec hp stop:
YG ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap HF(Banks & Buffer & fp0 & fp & sp & (Hp & Fp & Sp) & L & H & A & B & C & Al & Af & As0).
pose proof(fresh_globals _ _ _ _ HF)as G;pose proof(fresh_high _ _ _ _ HF)as Hi.
pose proof(fresh_old _ _ _ _ HF)as Hb;unfold Yo in Hb;rewrite Hp in Hb;injection Hb as <-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(YeK x ev rec(proj1 Banks))as(ptr & _ & Lo & Hr).
destruct(YBb o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W & Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(fresh_new _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(fresh_span _ _ _ _ HF)as Span;change(w2n Yy)with scratchStart in Span.
unfold YbK;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.


Lemma YihE(h:S)ev rec second:
mapped h ->Scratch h ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_prefix second)h(rjbL h ev rec).
Proof.
intros M Layout Fe Gap.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct I as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YbZy x z h ev rec hp(Yaa hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YaUu h en second _ M Layout Visit)as ScratchE.
destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(YaSR x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Ya3l e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
- exact(Ya3k e z hp(Yaa hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yaa;apply aligned_align)Room Cap Dest Run).
Qed.
End QbuE.

Module Qc6k.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbih QLy Qxl Qbiy Qer QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

 
Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=
match args with
|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.

Definition output_pair k size f args tail:prog 64:=
DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).

Definition YbPB(second:bool)f:=Yd7p f ||(negb second &&bool_decide(f=strlit "get_account")).
Fixpoint sender_pair second(fuel:nat) (q:prog 64):bool:=

match fuel,q with
|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>
bool_decide(g=strlit "alloc") &&fills_output k size f args &&
Yj7(sender_pair second n)(effect_function(YbPB second)5)tail
|_,_=>false end.




Lemma Yg4h second n q:
sender_pair second n q=true ->
exists fuel k size f args tail,n=S fuel /\q=output_pair k size f args tail /\
fills_output k size f args=true /\
Yj7(sender_pair second fuel)(effect_function(YbPB second)5)tail=true.
Proof.
destruct n as[|n];cbn[sender_pair];intros H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End Qc6k.

Module Qc6l.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qom QY QT QhS Qy3 QZ Qap QbV Qbw QaE Qxp Qij QaV QpV QQ QjM QFb QWu QiY Qao QJ QN QG QeN Qam QbU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst Yi.


Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Definition Yfij {F}(x z:state 64 F)ev:=
Y57 x z ev /\Yj z ev 168=Yj x ev 168.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YG ev.

Lemma Yfik i:i<280 ->i<>168 ->(ev+n2w 168)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma Yhov(x z:state 64 F)args p ls rt rr:
mapped x ->YD x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->Yfij x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Qy3.YaX9)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YBw en ev 16 M Fe E ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp v E Read Body)as(G & _ & W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yj;apply W;apply Yfik;lia].
+ rewrite G;auto.
+ intros a Low;apply W;apply(YbLe ev Fe a 16 Low);lia.
- pose proof(YNo en z tag ex(proj1 M)Body)as Eq.
split;[exact(YQL x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma Yhou(x z:state 64 F)args p ls rt rr:
mapped x ->YD x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yaf rr ->Yfij x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(Yafp(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YQL x z ev Eq D B)|unfold Yj;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(YdJx ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in *.
unfold Yj;set(addr:=(ev+n2w 168)%w).
assert(Safe:YeI(Yh guestFn_charge_gas)en addr).
{ apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 M)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i In;apply Yfik;cbn in In;intuition lia. }
exact(YgH(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
Lemma YfVN {F}(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yfij x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba)Enter Body Fl.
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

destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & High & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
- refine(conj D(conj B(conj _ _))).
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply Yab3;lia|apply Yab3;lia].
- unfold Yj;apply High;try(apply(Yfik ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc6l.

Module QaKl.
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
Import Qa61 QLy QcuQ QPl QbjO Qbdw Qaxv QHj Qxl QY QT Qclc Qbiy QbuE QbTU Qc6k Qkb Qan Qap QbY QUu QpV QxX QQ Qer Qab QFb Qao QJ Qbv Qag QN QZ Qqa Qc6l QG Qad Qae.
Import Qa5R.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).

Definition sender_scan builder(x:S):=rjbL e ev rec x /\YbPD ev bs pl rows n bo arr tx log msg fence first builder x /\
Yj x ev 168=Yj e ev 168 /\Yj x msg 152=Yj e msg 152 /\YbAZ e x msg.
Lemma YcKZ builder(x z:S):
sender_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yj z ev 168=Yj x ev 168 ->sender_scan builder z.
Proof.
intros(Ix & L & A & B & Link)Iz C W.
pose proof(Yk6P ev bs pl rows n bo arr tx log msg fence first builder x z
(proj1(proj1(proj1(proj1 Ix)))) (proj1(proj1(proj1(proj1 Iz))))C L)as Post.
refine(conj Iz(conj Post(conj(eq_trans W A)(conj _ _)))).
destruct(proj1(proj1 L))as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & Top & Fit & _).
change(w2n hp<=scratchStart)in Limit.
- refine(eq_trans _ B);unfold Yj;apply(proj2(proj2(proj2(proj1 C))));left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Init;destruct(proj1 C)as(D & Byte & _ & Writes).
destruct(proj1(proj1 L))as(hp & old & fresh & warm & H & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
refine(YbA0 x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 L))(proj1(proj1 Post))H D Byte _(Link Init)).
intros q _ U;apply Writes;left;lia.
Qed.

Lemma YdV8 early second p x f args:
reached(creation_cut early second)e p x ->YJ p f args ->
exists site,reached(creation_prefix second)e site x /\YJ site f args.
Proof.
destruct early;intros At Here.
- exact(YgN YKv _ _ _ _ _ _ _ _(reached_root _ _)At Here).
- exists p;exact(conj At Here).
Qed.

Lemma Yk6X builder second early:
mapped e ->YbY e Yc3 Yc2 YF ->w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
Y1H(creation_cut early second)e(sender_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply Yasn;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yaa hp size)).
{ destruct(proj1 I)as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yaa hp size)).
{ destruct I as(Ix & Live & A & B0 & Link).
refine(conj(YbZy x z e ev rec hp _ Fe Gap Out Ix)
(conj(YdWd ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)_)).
destruct(proj1(proj1 Live))as(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _).
pose proof(Yc7 x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(YdWd ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(YbA0 x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P
(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all: unfold Yj.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L & R & _).
change(w2n ev+280<=2965299200)in R;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
Theorem Ye6h builder(start:S) (second early:bool):
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
w2n YF<=w2n bs ->YG ev ->w2n rec+104<=w2n ev ->
YbY e Yc3 Yc2 YF ->
(second=false ->forall site args,YJ site(strlit "get_account")args ->
YcC(creation_prefix second)e(sender_scan builder)site(strlit "get_account")args) ->
YdX(creation_cut early second)e(sender_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yk6X builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=sender_scan builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B I;apply(YcKZ builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YQL x z ev E D B)|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yj;now rewrite(f_equal fst E:memory z=memory x)]).

assert(CheckCut:Yj7(sender_pair second 2)(effect_function(YbPB second)5)(creation_cut early second)=true)
by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yj7(sender_pair second depth)(effect_function(YbPB second)5)q=true ->
YdX(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(Yzp(creation_cut early second)e Q T _(Yoq _ _ Q T(YbPB second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(YdV8 early second site x _ _ At Here)as(w & V & Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(YdV8 early second site x _ _ At Here)as(orig & Ro & Co).
destruct(YgN YiY _ _ _ _ _ _ _ _ Root Ro Co)as(w & V & Hw).
refine(YcKZ builder x z(conj Ix Len) (YEE start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(YfVN start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(YcPQ start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold Ya5b in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(YcKZ builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
* exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(Yhou ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
refine(YcKZ builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
* exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
* exact(proj2(Yhov ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yg4h _ _ _ Sp)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QaKl.

Module Qb4y.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QeD QY QT QaRj QaY6 QbTU QbuD QaKl Qm7 Qan QaK QZ Qap QUu QpV QsK QQ Qa6 Qab QXQ Qai Qao QJ Qbv Qaa QN QkW QG Qam.
Import Qa5R.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yek6 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Yh guestFn_op_create)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
YJ site(strlit "get_account")args ->
YcC(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie & (Idx & Target) & _)Here x p ls rt r z At(Ix & Live)Enter Body Fl.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(Ya7U input ctxt s0 k lower a u e e ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yaje start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
split;[exact Iz|].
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
destruct Live as(Live & Slot & Msg & Links).
destruct(Yc8T ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic & Tc).
destruct(YafC input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(YeK x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YHS input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y2w x c msg eq_refl(Links H))))).
unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Post|].
refine(YaQM bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qb4y.

Module QFJ.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Definition Ya5I {F}(start b:state 64 F):=
(forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yke s ->evaluate(Yhl,s)=(None,t) ->YbOy QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell) /\
(forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yar s ->
evaluate(Yar,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell).
End QFJ.

Module Qbxp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import QayC QS2 QanJ QauI Qamd Qact QKi Qau1 QsK QkZ QaG Qaw QaK Qb8 Qcj Qjh Qae ReachKey QWx Qac.
End Qbxp.

Module QpW.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.

 
Definition YdgB(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
YlD bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
Yee(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.

Lemma YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
Yee a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Tx & Fence & Msg & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
exact(conj Floor(conj(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End QpW.

Module Qadb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QsK QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=Ygx op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Ygx op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Lemma YajE input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh(Yi7 op)))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
reached QG.entry_call start(Yh(Yi7 op))e ->
reached(YdN(Yh(Yi7 op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YJ site f args ->QJ.entry_call x f args p ls rt ->YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(price_route op Op)
e x site(proj1 M)At Mark)as(s & Price & Tail).
destruct(Yby0 op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
destruct(Yaqs price_site outside_price(Ygx op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)
_ _ e s _ false(cut_setup op Op)(proj1(price_scan op Op))M(proj1 J)(fun B=>False_ind _(Bool.diff_false_true B))Price eq_refl)
as(z & Rz & Rs & _).
refine(Yiy6 input ctxt s0 k lower op z s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig(Cb z Rz)Rs _ Tail Low Here En).
intros l ty Enter.
destruct(YgN Yhe _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Ygx op)]Reach Price(conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ l ty Call Enter)).
- destruct(price_shapes op Op)as(Closed & Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(Ygx op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[YalO]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(Yby0 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_ & Ix & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & Args & Look & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with |-YdG ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QY QaV.
Lemma YbFZ input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=244 \/op=250) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh(Yi7 op)))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
reached QG.entry_call start(Yh(Yi7 op))e ->
reached(YdN(Yh(Yi7 op)))e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YJ site f args ->QJ.entry_call x f args p ls rt ->YaT2(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(YfZO _ bs pl rows n bo arr tx log builder msg fence first
(YajE input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma YfSs input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yi7 op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
forall x p ls rt r z,reached(YdN(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL e ev rec z /\Yj z ev 112=Yj x ev 112.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
refine(YeFl input ctxt s0 k lower a u e e ev rec Yhe _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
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
Lemma YbqT input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yi7 op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl.
exact(proj1(YfSs input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)).
Qed.

Theorem Yaq0(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
YabY rec(set_locals ls(dec_clock x)).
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
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(Ygx op)site)eqn:Mk.
- apply YbaV in Mk;subst site;destruct Here as(_ & <-).
exists(ev+n2w 240)%w;exact(Y4K x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YaQ3 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(price_setup_route op Op)
z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid & Price & Tail).
destruct(YbqS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz price_site Ybwi price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm & _).
destruct(Yiy5 op _ z mid x(Ygx op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key & Word).
exists key;exact(Y4K x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr & Addr).
pose proof Px as(_ & _ & (Ex & _) & _).
exact(Yhob _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr
(Ynw x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(Yf6O s ev rec Sx)).
Qed.
End Qadb.

Module Qask.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QsK QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Definition priced_arg op(args:list(exp 64)):=match args with
|[Var Local name]=>bool_decide(name=Ygx op)
|_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Ygx op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Lemma Y5H input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yi7 op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
forall z,reached(YdN(Yh f0))e(Yn0 op)z ->YrM(Yn0 op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(Yn _ _ _ _ _ _ Rz R)as At.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed & Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(Ygx op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[YalO]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(Yby0 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_ & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgN Yhe _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YMU x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs & Args & Look & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws & Arg & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in *.
exact(Yb1q input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(Ynw en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(Yh2 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End Qask.

Module QxO.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QbQ Qj9 Qaw Qb8 Qap.
 
Definition YdRe(start:state 64 HostMemory.HostMemory)lower(code:N->Prop)
(success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
Y7(dec_clock x) ->code(w2n op) ->
~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->
YG ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Theorem YgGB input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdgB start lower ->Ymi start lower ->
YdRe start lower(fun v=>v=244 \/v=250) (Yawu).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w(w2n op))) ->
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
destruct(Yivg start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e f0 Kind Rl Re Fe=>WWcb e f0 Kind Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.

Theorem YkgE input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdgB start lower ->Ymi start lower ->Yeb8 start lower ->YbCG start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun H=>False_ind _(NLop H))P2 Arena). }
destruct(classic(exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun _=>Lz)P2 Arena). }
apply(YaNB start x y u pc Bx Run Ey P2).
exact(YgGB input ctxt s0 k lower D U P B AWH head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz).
Qed.
End QxO.

Module Q2s.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.
Lemma Yj2f op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YfD mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG mid bs pl rows n bo arr tx log builder msg fence first ->
Yabg mid ev val ->YasA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply YaS. }
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YP _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yako _ _ _ _(proj1(proj2(Yaa7 op Op)))Mu R Mark)as(-> & ->).
destruct(Yb6V g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(Ynw mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yh2 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(YaJt mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YTC mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
destruct(proj2(proj2(Yaa7 op Op)))as(rest & Eq);rewrite Eq in Here;destruct Here as(_ & <-).
refine(YbGZ u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yj39 input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(Ygx op)(ev+n2w 240)%w ->
YrM(Yey op)z P ->
reached(Yey op)z(YaCU op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Ygx op)]Yiu ls rt ->
reached QG.entry_call start Yiu(set_locals ls(dec_clock s))) ->
reached(YaCU op)s site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
YN4(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YaCU,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yako _ _ _ _(proj1(YauH 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
exact(YbGZ en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.


pose proof(YaH _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(Ya3E en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YaUD en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(YcWD input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(Yj2f op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YP _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yh2 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YTC y mid ev rv eq_refl Placed)(YaJt y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yaai input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(Yey op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YJ site f args ->QJ.entry_call x f args p ls rt ->YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e x site(proj1 M)At Mark)as(s & Price & Tail).
destruct(Yaxf op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(Yj39 input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgN YbU _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Ygx op)]Reach Price(conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ l ty Call Enter)).
- destruct(paid_shapes op Op)as(Closed & Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(Ygx op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[YalO]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(Yaxf op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_ & Ix & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs & Args & Look & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with |-YdG ?en _ _ _ _ _ _ _ _ _ _ _ _ =>exact(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Ya66 input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(Yey op)e site x ->lower<=clock x ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YJ site f args ->QJ.entry_call x f args p ls rt ->YaT2(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(YfZO _ bs pl rows n bo arr tx log builder msg fence first
(Yaai input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yb5I input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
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
YcC(before_mark YbU(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YUB f W Ne Nw)as Kind.
refine(YeFk input ctxt s0 k lower a u e e ev rec YbU _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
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
End Q2s.

Module QxA.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Definition YefB(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
forall bs pl rows n bo arr tx log builder msg fence first,
YlD bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->
Yee(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.


Lemma YdNk start lower:YefB start lower ->YdgB start lower.
Proof.
intros B head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop.
exact(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Lop))).
Qed.

Definition YhAi {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->
reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->
Yl e=Yl(YaY s(n2w 241)) ->Yaw s ev rec ->YG ev ->w2n rec+104<=w2n ev ->
forall site f args,f=strlit "is_account_alive" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(rjbL e ev rec)site f args.



Theorem paid_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YefB start lower ->Ymi start lower ->
bb_ww_callWS start lower ->bb_ww_callGS start lower ->YhAi start lower ->YcIk start lower ->YcIj start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YanG a z /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(YaNB start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yan=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YfQp start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok | or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YalJ input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>WS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiUV input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>GS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;exact(Alive a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap site f args Al Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
assert(Op:241=241 \/241=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
exact(Yb5I input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
End QxA.

Module Qb4z.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QXl Qax QQ Qamd Qao QJ QkZ QN Qy8 QKi Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.

Import Qab QU QH1 ReachKey QWx QjR Qpd QK6 Qau1 QsK Qag Qac Qap Qae Qaa Qaf.

Import Qan0 Qbe Qahc QCe QCS QbV.
Import Qam QacB Qawv QyJ Qa5z QSQ Qbw Q8T Qafe QbU Qbv QGP.
Example paid_warm_check op:(op=241 \/op=242) ->
rrk_check wcall wcx(YaMr op)YaSC(Ygx op)(YJN op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;reflexivity. Qed.


Theorem Yj3j {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
YcC(YJN op)s(fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y5t \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(Yb3K u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YbkW en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:YeI body en addr).
{ destruct B as[->| ->].
- apply(YcPT en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 Mu)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YgH body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.

Lemma Ycva {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM(YJN op)s P ->
forall site args,YJ site(strlit "calculate_delegation_cost")args ->
Yaw4(YJN op)s P(Ygx op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in *.
assert(Pen:P en)by(exact(Ynw x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs & _ & L & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YaUD en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.

Theorem Yj3z {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,YcO4 f=true ->YJ site f args ->Ybx0(YJN op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold YcO4 in Check;apply orb_true_iff in Check as[Effect|Pure].
+ apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(Yj3j op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+ intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs & A & Look & _);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbP 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(Ynw x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem YcuS {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,YJ site(strlit "calculate_delegation_cost")args ->
Yaw4(YJN op)s P(Ygx op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->Ya s(Ygx op)(ev+n2w 240)%w ->
forall mark allow,forallb(YaE mark allow)(functions guestAst)=true ->
rrk_check mark allow(YaMr op)YaSC(Ygx op)(YJN op)=true ->
forall site t,reached(YJN op)s site t ->mark site=true ->P t /\Ya t(Ygx op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yj3z op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,YaMr op q=true ->forall x y,reached(YJN op)s q x ->P x ->Ya x(Ygx op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold YaMr in L;apply orb_true_iff in L as[L|L].
- pose proof(Ydf _(YbP 5)q L x y None(YN _ _(proj1 M)_ _ Rq)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
- assert(Orig:q=YaCG(Ygx op))by(destruct q;try discriminate;apply andb_true_iff in L as[_ Eq];now apply bool_decide_spec in Eq).
subst q.
exact(YdJs x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,YaSC f=true ->YJ site' f args ->
Yaw4(YJN op)s P(Ygx op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold YaSC in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(YbO0 mark allow(YaMr op)YaSC(Ygx op)(YJN op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(YJN op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt & Kt).
exact(conj Pt Kt).
Qed.
End Qb4z.

Module QaB4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qa5z Qb4z.
Lemma Yj2r op(mid x:S)val ev:
(op=241 \/op=242) ->mapped mid ->Yabg mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & u & E & R)];[discriminate Bad|].
inversion E;subst.
- refine(YfNf g x val ev M(YTC mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as <- end;apply YaS.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>pose proof(YP _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Yako _ _ _ _(proj1(proj2(Yaa7 op Op)))Mu R eq_refl)as(Bad & _).
destruct Op as[->| ->];discriminate Bad.
Qed.
Lemma Yj38 op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->
mapped start ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrM main start P ->
reached main start(price_and_warm name(paid_tail op))s ->P s ->
reached(price_and_warm name(paid_tail op))s delegated_warm x ->
exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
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
refine(Yj2r op mid x rv ev Op(YP _ _ _ _ Call Ms)(YTC z mid ev rv eq_refl Placed)_ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YePr(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
YabY rec(set_locals ls(dec_clock x)).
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
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(Ygx op)site)eqn:Mk.
- apply YbaV in Mk;subst site;destruct Here as(_ & <-).
exists(ev+n2w 240)%w;exact(Y4K x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YaHw op e x site args Op M At Here Mk)as(-> & ->).
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e x delegated_warm(proj1 M)At eq_refl)as(mid & Price & Tail).
destruct(Yaxf op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm & _) & _).
destruct(Yj38 op _ e mid x(Ygx op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
Op M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key & Word).
exists key;exact(Y4K x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr & Addr).
pose proof Px as(_ & _ & (Ex & _) & _).
exact(Yhob _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr
(Ynw x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(Yf6O s ev rec Sx)).
Qed.

Lemma Ybia input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb.
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
exact(YePr a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QaB4.

Module QbTV.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import QbV Qax Qact QR9 QyJ Qao Qam.
Import ListNotations.
Open Scope N_scope.

Definition YanZ(q:prog 64):=negb(sender_site q) &&
match q with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition Yf3q:=Eval vm_compute in grow_bad YanZ[]20.
Definition Ycn4 f:=negb(Ydv Yf3q f) || bool_decide(f=strlit "ext_code_of") ||
bool_decide(f=strlit "calculate_delegation_cost").
Definition YaVK:=excludes_site YanZ Ycn4.
Definition Yewk(item:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst item=strlit "ext_code_of") || YaE YanZ Ycn4 item.

Example getter_closed:forallb Yewk(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example getter_roots op:(op=241 \/op=242) ->YaVK(Yey op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Lemma YiWa fs f ps body sh:
forallb Yewk fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->
Ycn4 f=true ->f=strlit "ext_code_of" \/YaVK body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold Yewk,YaE in Closed;cbn[fst snd]in Closed;rewrite A in Closed.
apply orb_true_iff in Closed as[Yes|No];[left;now apply bool_decide_spec in Yes|right;exact No].
Qed.
Lemma YiV5 f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->
Ycn4 f=true ->f=strlit "ext_code_of" \/YaVK body=true.
Proof. exact(YiWa(functions guestAst)f ps body sh getter_closed). Qed.
Local Opaque guestAst Yi Yf3q.
Lemma Yewj {F} (s:state 64 F)f args b ls rt:
code s=Yi ->entry_call s f args b ls rt ->Ycn4 f=true ->f=strlit "ext_code_of" \/YaVK b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YiV5 f ps body sh D A).
Qed.

Section Origin.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition Yevv(q:prog 64)(u:state 64 F):=exists site x args ls rt,
reached root start site x /\YJ site(strlit "ext_code_of")args /\
entry_call x(strlit "ext_code_of")args q ls rt /\u=set_locals ls(dec_clock x).

Lemma YiVZ p(s:state 64 F)q u:code s=Yi ->
reached root start p s -> child_run p s q u ->YaVK p=true ->
YaVK q=true \/Yevv q u.
Proof.
intros C At Step;destruct Step;unfold YaVK;cbn[excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- assert(A:Ycn4 f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto).
destruct(Yewj _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q as[A _].
destruct(Yewj _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Lemma YiGE(x:state 64 F)args q ls rt u b:
code x=Yi ->entry_call x(strlit "ext_code_of")args q ls rt ->
child_run q(set_locals ls(dec_clock x))b u ->YaVK b=true.
Proof.
intros C(vs & _ & L & _)E.
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fc L)as Eq;rewrite Eq in E.
assert(Sh:exists t,Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]t /\YaVK t=true)by(eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(t & Sh & Safe).
rewrite Sh in E;inversion E;subst;try exact Safe.
match goal with En:entry_call _ _ _ _ _ _|-_=>
destruct(Yewj _ _ _ _ _ _(C:code(set_locals ls(dec_clock x))=Yi)En ltac:(vm_compute;reflexivity))as[Bad|Ok];[discriminate Bad|exact Ok]end.
Qed.
Theorem YbZS q u:code start=Yi ->YaVK root=true ->
reached root start q u ->YanZ q=true ->Yevv q u.
Proof.
intros C Safe R Mark.
assert(J:YaVK q=true \/Yevv q u).
{ clear Mark;induction R;[now left|].
destruct IHR as[A|(site & x & args & ls & rt & At & Here & Enter & ->)].
- exact(YiVZ _ _ _ _(YN _ _ C _ _ R)R H A).
- left;exact(YiGE _ _ _ _ _ _ _(YN _ _ C _ _ At)Enter H). }
destruct J as[J|J];[|exact J].
unfold YaVK in J;destruct q;cbn[excludes_site]in J;rewrite Mark in J;discriminate J.
Qed.
End Origin.
End QbTV.

Module Qbr4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.
Import QbTV Q2s QR9 Qi7 QUA QeR.

Lemma YfWd(x:S)args p ls rt:
mapped x ->YaT2 x ->
YJ(Yh guestFn_ext_code_of)(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & _ & _ & R & I & Addr & Target)
(_ & <-) (vs & Av & L & _).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr")]=Some vs)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
match goal with |-Yak ?en _ _ _ _ _ _ _ _ _ _ _ _ /\ _ =>
exact(conj(YPP x en _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl)
(conj(proj1(YfL en bs tx key(YdD x en _ _ eq_refl I)
(YCQ x en _ _ _ Target eq_refl eq_refl eq_refl)))eq_refl))
end.
Qed.
Lemma YbvH input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:YanZ site=true).
{ unfold YanZ;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(YbZS _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(YfWd _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Ya66 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qbr4.

Module QbTW.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
End QbTW.

Module Qaez.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Definition Yauu op:=match paid_tail op with DecCall _ _ _ _ t=>t|_=>panLang.Skip end.
Lemma Ybh6 op:(op=241 \/op=242) ->
paid_tail op=YapV(Yauu op).
Proof. intros[->| ->];reflexivity. Qed.

Example alive_code_path:
route_to YbGt alive_call YVs(Yey 241)=Some(paid_tail 241) /\
YVs(strlit "ext_code_of")=true.
Proof. split;vm_compute;reflexivity. Qed.
Example sender_code_path op:(op=241 \/op=242) ->
route_to YbGt sender_site Yalh(Yey op)=Some(paid_tail op) /\
Yalh(strlit "ext_code_of")=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma Yaxe input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(Yey op)e site x ->lower<=clock x ->
forallb(YaE mark allow)(functions guestAst)=true ->
route_to YbGt mark allow(Yey op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->
mark site=true ->mark(paid_tail op)=false ->
exists z,reached(Yey op)e(Yauu op)z /\reached(Yauu op)z site x /\
YdG z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route & Ok)Mark No.
destruct(Yahy YbGt mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s & Price & Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Ybh6 op Op)in Edge;unfold YapV in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;
pose proof(YaT _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs & _ & L & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YJ(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Ybh6 op Op);split;reflexivity).
destruct(YgN YbU _ _ _ _ _ _ _ _ Reach Price Here)as(a & R & Call).
pose proof(YaH _ _ _ _ Rest)as Bound.
pose proof(YaH _ _ _ _(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(YiEk input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as(Ix & key & Addr & Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_ =>
change(clock x<=clock y)in Bound;
pose proof(YcWB input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;
apply(Yfh y);[reflexivity|exact Iy]
end.
Qed.

Fixpoint alive_path(q:prog 64):bool:=
if alive_call q then
match q with
|DecCall _ _ f _ t=>YVs f && excludes_site alive_call YVs t
|_=>false end
else match q with
|Dec _ _ _ t=>alive_path t
|Seq p t=>alive_path p &&excludes_site alive_call YVs t
|If _ p t=>alive_path p &&alive_path t
|panLang.Skip=>true
|_=>false end.
Example paid_alive_path:alive_path(Yauu 241)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YalZ {F} p:alive_path p=true ->forall(s x:state 64 F)site,
code s=Yi ->reached p s site x ->alive_call site=true ->Yl x=Yl s.
Proof.
induction p;intros Scan st0 st1 site C At Mk;cbn[alive_path alive_call]in Scan;try discriminate Scan;
try solve[match type of Scan with context[if ?b then _ else _]=>destruct b in Scan;discriminate Scan end];
destruct(Ya5 _ _ _ _ At)as[(_ & <-)|(q & u & Edge & Tail)];try reflexivity;
pose proof(Ye5 _ _ _ _ C Edge)as Cu;inversion Edge;subst.
- exact(IHp Scan _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;pose proof(YaT _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
- apply andb_true_iff in Scan;match type of Tail with reached(if ?b then _ else _)_ _ _=>destruct b end;
[exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk)|exact(IHp2(proj2 Scan)_ _ _ Cu Tail Mk)].
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ alive_closed _ _ _ _ _ _ C E(proj1 Scan))as Safe;
pose proof(YaT _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(YaT _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
Qed.
End Qaez.

Module QbAe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.
Import QbTV Q2s QR9 Qi7 QUA QeR.

Import QbuB Qaez Q7M QZh.
Lemma YePg input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
YcC(before_mark YbU(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yd9U input ctxt s0 k lower a u e e ev rec YbU _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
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
End QbAe.

Module QbTX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Import Qad QdO Qbf QaZQ QaF QaJ QTs Q3J Qafe Qbw QbU Qp1 Qbe QCS.
Import Q8P Qaez QaMl QbDr Qci Qadi QrS Qa0 QbOH Qa8H.

Definition Yk6t op:=before_mark Yqw(Yauu op).
Definition sender_tail op:=match route_to Yqw sender_site Yalh(Yauu op)with
|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition YbyQ op:=Seq(discard "extend_memory"[YZ8])(sender_tail op).
Definition sender_leaf q:=YqI q ||arithmetic_read_only(arithmetic_reader 12)q.
Definition Ye57 f:=arithmetic_reader 12 f ||bool_decide(f=strlit "charge_gas") ||
bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "is_account_alive").

Lemma YcA2 op:op=241 \/op=242 ->
route_to Yqw sender_site Yalh(Yauu op)=Some(YbyQ op) /\
checked_sequence_spine Yqw YbYJ(Yauu op)=true /\
checked_binding_spine sender_site Yalh(sender_tail op)=true /\
fallthrough_check sender_leaf Ye57(Yk6t op)=true /\
fallthrough_check sender_leaf(fun _=>false)(before_mark sender_site(sender_tail op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.

Section Contexts.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>YbPC x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yk6I main(s t:state 64 F)allow:
YG ev ->mapped s ->P s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->YJ site f args ->Ybx0 main s P site f args) ->
evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Calls Run.
refine(YcmN main s P(Yg4c ev bs pl rows n bo arr tx log builder msg fence first)
sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;exact(Yg4p ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store J E).
- pose proof(Ydf _(YbP 12)q Read x y None(YN _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);destruct J as(V & Ix).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Yh2 x y _ _ _ _ _ _ _ _ _ _ _ _ Ix Data D B).
Qed.
End Contexts.
End QbTX.

Module Qcld.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Import Qad QdO Qbf QaZQ QaF QaJ QTs Q3J Qafe Qbw QbU Qp1 Qbe QCS.
Import Q8P Qaez QaMl QbDr Qci Qadi QrS Qa0 QbOH Qa8H.

Import QbTX Qce Qah QNI.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Yme(Yey op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Qcld.

Module Qcle.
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

Import Qbe Qh1 QyJ QR9 QbDr Qci QOU QHj Qxl QY QT Qa2 Qnv Qkb Qjf QcK QZ Qap QbV Qbu Qbw QbQ QTs QFp Qbr Qp1 QpV QxX QQ QjR QeV Qbp Qer Qab QaMl Q3J Qao QJ Qbv Qag QbA Qj6 QN Qet Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import QatO.
Import ListNotations.
Definition YgGL op:=before_mark Yqw(Yey op).
Definition YeTf f:=Yakl f &&negb(bool_decide(f=strlit "extend_memory")).
Lemma YgGK op:op=241 \/op=242 ->
Yj7 YqI(effect_function YeTf 5)(YgGL op)=true /\
checked_sequence_spine Yqw YbYJ(Yey op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem Ykg5 {F} op(e y o:state 64 F)ev rec r:
(op=241 \/op=242) ->mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(Yey op)e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(YgGL op,e)=(r,y) ->YaU r ->
rjbL o ev rec y.
Proof.
intros Op M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
pose proof(proj1(YgGK op Op))as Check.
refine(Yzp _ e Q T _(Yoq _ _ Q T YeTf _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root(Yey op)e)At Here)as(q0 & R0 & Call0).
unfold YeTf,Yakl in B;repeat rewrite andb_true_iff in B;destruct B as((B & Ng) & Ne).
apply Bool.negb_true_iff in Ne;assert(Nex:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YRE,cc_bnd,Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ exact(Writers q0 f args ltac:(rewrite Wr;reflexivity)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ rewrite Ga in Ng;discriminate Ng.
+ exact(Writers q0 f args ltac:(apply orb_true_iff;right;exact Ia)Nex Call0 x p ls rt r0 z R0 Ix Enter Body Fl).
+ apply bool_decide_spec in Cg;subst f.
exact(Ybcs _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma YfVQ {F} op(e x o:state 64 F)ev rec site:
(op=241 \/op=242) ->mapped e ->YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(Yey op)e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->reached(Yey op)e site x ->Yqw site=true ->rjbL o ev rec x.
Proof.
intros Op M Fe Gap Wr Ie At Mk.
destruct(YfW _ _ _ _ _(sequence_spine_path Yqw YbYJ expansion_closed _
(proj2(YgGK op Op))e x site(proj1 M)At Mk))as(y & Run & Same).
exact(rjbL_data o y x ev rec(eq_sym Same)(Ykg5 op e y o ev rec None Op M Fe Gap Wr Ie Run Logic.I)).
Qed.
End Qcle.

Module Qclf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Import Qad QdO Qbf QaZQ QaF QaJ QTs Q3J Qafe Qbw QbU Qp1 Qbe QCS.
Import Q8P Qaez QaMl QbDr Qci Qadi QrS Qa0 QbOH Qa8H.

Import QbTX Qce Qah QNI.

Import QhS QjM Qxp Qcld Qcle.
Example sender_skip_expansion:excludes_site sender_site Yalh(discard "extend_memory"[YZ8])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yg32 op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n rec+104<=w2n ev ->
reached(Yey op)e(YbyQ op)m ->rjbL o ev rec m ->
YbPC m ev bs pl rows n bo arr tx log builder msg fence first ->
reached(YbyQ op)m site x ->sender_site site=true ->
YdG x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Reach Op M Fe Gap At((Sx & _) & Bf & Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YbyQ in Tail,At.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[discriminate Mk|].
pose proof(Ye5 _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaT _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(YcW m u None(strlit "extend_memory")[YZ8]E)as(b & ls & rt & rv & y & Enter & Body & Frame & _).
pose proof Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in *.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgN YbU _ _ _ _ _ _(strlit "extend_memory")[YZ8]Reach Rc(conj eq_refl eq_refl))as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YMU m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Yrr start en C Hit)as(amount & Arg & Small).
destruct(YoQ en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & _ & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Py:YbPC y ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(YEf ev bs pl rows n bo arr tx log builder msg fence first m y P);try solve[exact D|exact B|exact Low].
- intros k In;apply Keys;cbn in In|-*;tauto.
- apply Keys;cbn;tauto. }
pose proof(Yg4c ev bs pl rows n bo arr tx log builder msg fence first y u Frame Py)as Pu.
destruct(YcA2 op Op)as(_ & _ & Spine & _ & Check).
destruct(YfW _ _ _ _ _(Qadi.binding_spine_path sender_site Yalh sender_closed _
Spine u x site Cu Rest Mk))as(t & Run & Same).
pose proof(YP _ _ _ _ E Mm)as Mu.
destruct(Yk6I ev bs pl rows n bo arr tx log builder msg fence first _ u t _ Fe Mu Pu Check ltac:(intros ? ? ? Bad;discriminate Bad)Run)as(_ & It).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yh2 t x _ _ _ _ _ _ _ _ _ _ _ _ It(eq_sym Same)).
+ rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+ rewrite Byte;exact(QNI.reached_byte_order _ _ _ _ Rest).
Qed.
End Qclf.

Module Qadc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Import Qad QdO Qbf QaZQ QaF QaJ QTs Q3J Qafe Qbw QbU Qp1 Qbe QCS.
Import Q8P Qaez QaMl QbDr Qci Qadi QrS Qa0 QbOH Qa8H.

Import QbTX Qce Qah QNI.

Import QhS QjM Qxp Qcld Qcle.
Import QbQ Q2s Qclf QbAe QaB4 QZh Qet.
Example cc_no_alive:excludes_site alive_call YVs(Yey 242)=true.
Proof. vm_compute;reflexivity. Qed.
End Qadc.

Module QbTY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qalb QUK QH1 Qas QT QU QXl Q4j QGP Qbd Qax Qap QCX Qhk Q71 Qbi Qbz QKZ QQ Qgf QEI Q1s Q7D QaAR Q8p Qao QJ QN.
Import QaE9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qatm Qbs Qab Qaa Qaf QjR QK6 Qac Qag QaB2 QaB1 Qam Qpd Qy8 Qan0 QayT.


Import Qaj Qae QvG Qai Qan Qa6 QaCD QG QbZ.
Import SourceSemantics Parameters.
Import extra.


Import QaG QWa QaB3.


Import QWe QZ QaN.

Import QaEL QKi QkZ QanJ QCX Qkb.

Import QaCQ QpV Qbv QaK QS2 Qb8 Qaw Qcj Qjh QbV QbZ.


Import QayC Qte QSQ Qawv QauI Qamd Qact Qau1 QsK ReachKey QWx.
Import Qa25 QyJ Qxq Qgx.
Import Qbu Q5G Qa5z.

Import QbPx QR9 Q7M.

Import Qad QdO Qbf QaZQ QaF QaJ QTs Q3J Qafe Qbw QbU Qp1 Qbe QCS.
Import Q8P Qaez QaMl QbDr Qci Qadi QrS Qa0 QbOH Qa8H.

Import QbTX Qce Qah QNI.

Import QhS QjM Qxp Qcld Qcle.
Import QbQ Q2s Qclf QbAe QaB4 QZh Qet.
Import Qadc Qbua Qb3A Q8v QY QaE4 QaE QyH QN1 Qatj Qi7 QUA.

Definition Yk6R(op:N)(h x:S)ev(bs:word 64)tx:=
exists pm addr,Yj h ev 112=panSem.Word pm /\
(if op=?241 then Yj x pm 32=panSem.Word addr
else YaaW ev(pm+n2w 32)%w /\Yj h pm 32=panSem.Word addr) /\
(w2n addr+20<=w2n bs \/ (w2n Yy<=w2n addr /\w2n addr+20<=dimword 64) \/Y7S true x tx addr).

Lemma sender_runtime op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
Yk6R op h x ev bs tx ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here(vs & Av & Look & _)Ix(pm & addr & Ptr & Cell & Key).
pose proof(binding_spine_path sender_site Yalh sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YdV5 h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site(Yey op)=Some args).
{ rewrite(Ycgy _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YRW]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold YRW in Av;cbn[eval]in Av;rewrite(Ybc _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
change(Yj x pm 32=panSem.Word addr)in Cell;unfold Yj in Cell;rewrite Cell in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
change(YaaW ev(pm+n2w 32)%w /\Yj h pm 32=panSem.Word addr)in Cell;destruct Cell as(Safe & Old).
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
assert(Phase:account_key_phase true x tx addr).
{ destruct Key as[Low|[High|Heap]].
- exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YaIo x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Heap. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YPP x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(account_key_phase_frame true x en tx addr eq_refl Phase)|].
unfold en.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End QbTY.

Module QblV.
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
Import QaA QaB Qkh Qaf6 QY QT QX0 Qpd QU QE7 QXl Q4j QcK QZ Qap QQ Qgr QEI QOR QFb Q1s Qbq Qaka Qac Qag QtZ QbA Q9n Qbs Qbf QPs QaR QN Qaq Qar QaO QcZ Qhz Qsz Qad Qam Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YWS(s t:S)ev bs tx msg fence first:=
Yk1 s t ev msg /\YeG s t bs tx msg fence first.
Lemma YGF(s t u:S)ev bs tx msg fence first:
YWS s t ev bs tx msg fence first ->YWS t u ev bs tx msg fence first ->
YWS s u ev bs tx msg fence first.
Proof.
intros(C & R)(D & T);exact(conj(YpA s t u ev msg C D)(YpL s t u bs tx msg fence first R T)).
Qed.
Lemma pass_frame(s t:S)ev bs tx msg fence first:
Yl t=Yl s ->YWS s t ev bs tx msg fence first.
Proof.
intros E;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal(@memory _ _)E:memory t=memory s).
- intros owns R;exists owns;split;[exact(YgR s t _ _ _ _ _ _ E R)|auto].
Qed.
Theorem YkFH(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YG ev ->YG root ->mapped s ->
let tab:=Y8(memory s)ev 168 in
YfD s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Ywu s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YWS s t ev bs tx msg fence first.
Proof.
intros EvFr Fr M tab((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) (start & Start & Rel)Tab K V Run.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:Yv a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yv a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybo).
rewrite <-Addr in Tab,Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
destruct(Yccf s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep & Fit).
pose proof(YbiI s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YbO5 s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop & tgt & Hp & Span & _ & _ & _ & New & Regions).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YA;lia].
apply(proj1(YeZ(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(Ycu s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }
assert(Word:forall child,YG child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & MsgEnd & _).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
split.
- split;[exact(Msg 32 ltac:(lia))|intros addr Big;apply High;change(w2n Yy)with scratchStart;pose proof(proj1 EvFr);lia].
- intros owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YaCO s t bs pl rows n bo arr tx log builder msg fence first O warm_fields
(Build_record_table 152 20 24 4)a hp key value ret RO BsR TxR MsgR(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)
as(_ & _ & _ & _ & _ & _ & _ & Post & _).
exists O;split;[exact Post|intros q len I;now left].
Qed.
Theorem YgRO(s t:S)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
YG child ->YG root ->mapped s ->YfD s child rec root bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Ywu s(Y8(memory s)child 168)addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
YWS s t child bs tx msg fence first.
Proof.
intros Fr Root M Live Addr Rel Run.
set(tab:=Y8(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Yca s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybo s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:YfD en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ynw s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_ & _ & _ & (Av & Sv) & a & b & Tables & Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybo).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YGF s en t child bs tx msg fence first(pass_frame s en child bs tx msg fence first eq_refl)_).
refine(YGF en fin t child bs tx msg fence first _(pass_frame _ _ _ _ _ _ _ _ FrT)).
exact(YkFH en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M
(Ynw s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Rel eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma YioR(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s(strlit "code_address")key ->Ywu s(Y8(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->YWS s t ev bs tx msg fence first.
Proof.
intros M Fr Root P Live Word Key E;destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
refine(YGF s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YGF en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
exact(YgRO en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M
(Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Addr Key Run).
Qed.
Theorem Ykgl(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yabg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YRL,s)=(None,t) ->YWS s t ev bs tx msg fence first.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;apply pass_frame;reflexivity.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YbXt s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
apply(YGF s mid t ev bs tx msg fence first).
{ destruct(YcW s mid None _ _ C)as(pc & ls & rt & rv & z & Enter & Body & Frame & _).
destruct Live as(_ & _ & (Ev & _) & _ & a & b & RM & _).
exact(YAN s mid ev bs pl rows n bo arr tx log builder msg fence first RM
(Yaa1 s z mid ev(YdJx ev Fr s z _ _ pc ls rt rv(or_introl eq_refl)M Ev Enter Body)
(YQL z mid ev(f_equal(@Yx _)Frame)(f_equal memaddrs Frame)(f_equal be Frame)))). }
refine(YioR mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YP _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End QblV.

Module Qcwa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QyJ Qa5z QayT Qci Qadi QH1 QY QT Qpd QU QZ Qap QbV QCX Qbw QNI QQ QacB QWx QEI Qb25 Qab QblV QFb Qan0 Qaf QJ Qac Qag Qbs QN Qafe Qy8 Qam QbU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjWC(s t:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YG root ->YlM s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Ya s name(ev+n2w 240)%w ->evaluate(YaCG name,s)=(None,t) ->YWS s t ev bs tx msg fence first.
Proof.
intros M Fr Root(Live & Ix & Handles)Word E.
pose proof(YdJs s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(YcW s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(Y4K s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:YfD en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(Ynw s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
refine(YGF s en t ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)_).
refine(YGF en z t ev bs tx msg fence first _(pass_frame z t ev bs tx msg fence first Frame)).
refine(YgRO en z ev rec root bs pl rows n bo arr tx log builder msg fence first _ rv Fr Root M Pen Addr _ Run).
destruct Live as((hp & fp & top & (Hp & _) & _) & _).
exists hp;split;[exact Hp|right].
destruct Fr as(Floor & Roof & _).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yf2V(u t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:
mapped u ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
YlM u ev rec root bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->
YWS u t ev bs tx msg fence first.
Proof.
intros Mu Fr Root Sep Kind(Live & Ix & Handles)Enter Run;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y5t \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y5t,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(W:forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:YeI body en addr).
{ destruct B as[->| ->].
- apply(YcPT en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YAI(Yh guestFn_charge_gas)en ev(Ydv[]) [64;184]addr(proj1 Mu)Ev(Yyb[]0 eq_refl) (YvH[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YgH body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
}
pose proof(YbkW en t body r B(proj1 Mu)Run)as G.
apply(YAN u t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)).
refine(conj Dom(conj End(conj _ _))).
- intros k In;now rewrite G.
- intros addr Range;apply W;intros i In;apply(YbLe ev Fr addr i Range);cbn in In;intuition lia.
Qed.

Lemma YcNo(x y:S)ev bs tx msg fence first:
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
YWS x y ev bs tx msg fence first.
Proof.
intros E D B;split.
- split;[unfold Yj|intros a H];now rewrite(f_equal fst E:memory y=memory x).
- intros owns R;exists owns;split;[|auto].
apply(Ycua x y bs tx msg fence first owns R D B).
+ intros;now rewrite(f_equal snd E:globals y=globals x).
+ intros;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Theorem Yj2q op(s t:S)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
let J:=fun x=>YlM x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(Ygx op)(ev+n2w 240)%w ->evaluate(YcuT op,s)=(None,t) ->YWS s t ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo J Js Word Run.
set(P:=fun x=>J x /\YWS s x ev bs tx msg fence first).
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y E(Jx & H);split;[exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Jx)|exact(YGF s x y ev bs tx msg fence first H(pass_frame x y ev bs tx msg fence first E))]. }
cut(P t);[intros H;exact(proj2 H)|].
destruct(YdKX op Op)as(_ & Checked & Keeps).
refine(YctQ(YcuT op)s P(Ygx op)(ev+n2w 240)%w Same(YaMr op)YbCQ _ _ _ Checked Keeps s t(reached_root _ _) (conj Js(pass_frame s s ev bs tx msg fence first eq_refl))Word Run).
- intros q Q x y At(Px & W)Key E;apply orb_true_iff in Q as[Read|Warm].
+ pose proof(Ydf _(YbP 5)q Read x y None(YN _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);split;[exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YGF s x y ev bs tx msg fence first W(YcNo x y ev bs tx msg fence first Data D B))].
+ assert(Orig:q=YaCG(Ygx op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;split;[exact(Yc0a x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E)|exact(YGF s x y ev bs tx msg fence first W(YjWC x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E))].
- intros site f args Q Here x body ls rt rv y At(Px & W)Key Enter E.
unfold YbCQ in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+ destruct Enter as(vs & _ & Look & _);pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbP 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);split;[exact(Ypj x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px)|exact(YGF s x y ev bs tx msg fence first W(YcNo x y ev bs tx msg fence first Data D B))].
+ apply bool_decide_spec in Charge;split;[|exact(YGF s x y ev bs tx msg fence first W(Yf2V x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_introl Charge)Px Enter E))];eapply YbHp;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+ apply bool_decide_spec in Cost;split;[|exact(YGF s x y ev bs tx msg fence first W(Yf2V x y ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt _(path_mapped _ _ _ _ M At)Fr Root Geo(or_intror Cost)Px Enter E))];eapply YbHp;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem Yktc op(s x:S)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
YlM s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(Ygx op)(ev+n2w 240)%w ->
reached(YJN op)s goal x ->price_site goal=true ->YWS s x ev bs tx msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YdKX op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfW _ _ _ _ _ Path)as(t & Run & Mem).
pose proof(Yj2q op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(YGF s t x ev bs tx msg fence first Jt);apply(YcNo t x ev bs tx msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QNI.reached_byte_order _ _ _ _ At)].
Qed.
End Qcwa.

Module Qcb6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa25 QyJ Qa5z Qalb Qatm Qxq QT Qpd QU Qkb QXl QGP Qbd QSQ Qax QTI Qan QZ Qap QCX Qgx QaN Qhk Q71 Qbi QvG QWe QaB3 QsK QKZ QQ Qa6 Qab Qaez QbPx Qai Q1s Q7D Qan0 Q8p Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition scratch_below(s:S)(rec:word 64):=
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n sp<=w2n rec.

Lemma Ye7b(s:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
YfD s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->scratch_below s rec.
Proof.
intros(_ & (fp & sp & _ & G & _ & H) & _);exists sp;auto.
Qed.
Lemma YiD9 op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YfD mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG mid bs pl rows n bo arr tx log builder msg fence first ->
Yabg mid ev val ->YasA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec /\YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply YaS. }
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YP _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yako _ _ _ _(proj1(proj2(Yaa7 op Op)))Mu R Mark)as(-> & ->).
destruct(Yb6V g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(Ynw mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yh2 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(YaJt mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YTC mid g _ _ eq_refl Placed)Dl(Project 1)Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
destruct(proj2(proj2(Yaa7 op Op)))as(rest & Eq);rewrite Eq in Here;destruct Here as(_ & <-).
split.
{ apply(Ye7b u ev rec bs pl rows n bo arr tx log builder msg fence first).
exact(YeS4 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(Ynw mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(YTC mid g _ _ eq_refl Placed)Dl(Project 1)Gate). }
refine(YcPK u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma YiEt input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(Ygx op)(ev+n2w 240)%w ->
YrM(Yey op)z P ->
reached(Yey op)z(YaCU op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Ygx op)]Yiu ls rt ->
reached QG.entry_call start Yiu(set_locals ls(dec_clock s))) ->
reached(YaCU op)s site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
scratch_below x rec /\YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YaCU,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yako _ _ _ _(proj1(YauH 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
split;[exact(Ye7b s ev rec bs pl rows n bo arr tx log builder msg fence first Live)|].
exact(YcPK en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

pose proof(YaH _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(Ya3E en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YaUD en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(YcWD input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(YiD9 op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op(YP _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yh2 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YTC y mid ev rv eq_refl Placed)(YaJt y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YiEl input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(Yey op)e site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->scratch_below x rec /\YbGo bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e x site(proj1 M)At Mark)as(s & Price & Tail).
destruct(Yaxf op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(YiEt input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgN YbU _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Ygx op)]Reach Price(conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ l ty Call Enter)).
Qed.
End Qcb6.

Module Qcwb.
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
Import Qi7 QdV QaA Qf8 Qbe QaB QjY QaLU Qkh Qaa3 QGw QciK QDM Qaw7 Qaf6 Qas QT QX0 QU Qbd QaBE Qape Qdl Qan Qbg Qaj QLH Qhk QvG QrT QKZ QQ QbZ QcQ Qa6 Qat Qsk Qn5 QOR Qab Qai QbD QJ Qac Qag Q1r Qgh QWI Qaa QaQ0 QaG QaR QN QG Qaz QaO Qam QaT Qvr Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import extra.
Theorem Yh5w {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YeG s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yp6 s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(YSi s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSi s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YaI1 entry z bs tx msg fence first O
(YgR en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(YbLx u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h(YgR z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YSi mid t _ _ _ _ _ _ Imid All D B).
Qed.
Theorem Yhvc input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
YeG en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yp6 en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
Theorem YfWj input ctxt s0 k ex ef v lower(ev sp:word 64)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
YdG ex bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->Ya ex(strlit "addr")target ->YdQ ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->scratchStart<=w2n ev ->
Yk1 ex ef ev msg /\YeG ex ef bs tx msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run Sp Bound Floor.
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

pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfh ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm & Cache & Idx).
pose proof(Yaar input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl
(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(Yfh z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.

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
pose proof(Yfh u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2 & C2 & I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Hit.
destruct(YfL en bs tx target Idx(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl))as(Kp & Kb).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
pose proof(eq_trans Ft1(eq_trans Ft2(Yjk _ _ _ _ Tail2)):Yl ef=Yl z2)as Final.
split.
- split.
+ destruct(YaSV input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Body ltac:(lia)Sponge target Kp Kb eq_refl Rm)as(_ & Cell & _).
destruct(Yf3j en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Cell2 & _).
exact(eq_trans(proj1(Ygl z2 ef tx msg Final)) (eq_trans Cell2 Cell)).
+ intros a H;rewrite(f_equal(@memory _ _)Final:memory ef=memory z2).
rewrite(Ya8Z en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 a ltac:(change(w2n Yy)with scratchStart;lia)).
exact(Y1a input ctxt s0 k en z v1 a sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Rm target Kp eq_refl Sp ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- apply(Yt6 ex z2 ef bs tx msg fence first Final).
apply(YpL ex en2 z2 bs tx msg fence first).
+ apply(Yt6 ex z en2 bs tx msg fence first eq_refl).
apply(YpL ex en z bs tx msg fence first).
* apply(Yt6 ex ex en bs tx msg fence first eq_refl);intros owns R;exists owns;auto.
* exact(Yhvc input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Body ltac:(lia)Rm Sponge target Kp Kb eq_refl).
+ exact(Yh5w en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2).
Qed.
End Qcwb.

Module Qc6m.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qma Qbe QyJ QR9 Qci Qadi Qxq QT Qkb Qax QhS QCS Qap QaJ Qgx QrS Qxp Qbi QNI Qbz QpV QsK QQ QjM Qab QFb Qclf QbTX Q8P Qaf QJ Qac Qag Qbs QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Section Tail.
Context(o:S)(ev:word 64).
Local Abbreviation P:=(fun x:S=>FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Y57 o x ev).
Lemma Ygww(s t:S):Yl t=Yl s ->P s ->P t.
Proof.
intros E(V & W);split;[rewrite(f_equal(@globals _ _)E:globals t=globals s);exact V|].
exact(Yaa1 o s t ev W(YQL s t ev(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
Qed.

Lemma YjXf main(s t:S):
YG ev ->mapped s ->P s ->fallthrough_check sender_leaf(fun _=>false)main=true ->
evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Run.
refine(YcmN main s P Ygww sender_leaf(fun _=>false)
_ ltac:(intros ? ? ? Bad;discriminate Bad)main Check s t(reached_root _ _)I Run).
intros q Pass x y R(V & J)E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;split;[rewrite(proj2(Ybi _ _ _ _ E));exact V|].
exact(Yaa1 o x y ev J(YgwG ev Fe x y _ _ Store V E)).
- pose proof(Ydf _(YbP 12)q Read x y None(YN _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Yaa1 o x y ev J(YQL x y ev Data D B)).
Qed.
End Tail.
Theorem Yg33 op(start e m x o:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:
code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n rec+104<=w2n ev ->
reached(Yey op)e(YbyQ op)m ->rjbL o ev rec m ->
YbPC m ev bs pl rows n bo arr tx log builder msg fence first ->
reached(YbyQ op)m site x ->sender_site site=true ->
Y57 m x ev.
Proof.
intros C Reach Op M Fe Gap At((Sx & _) & Bf & Ba)P Tail Mk.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YbyQ in Tail,At.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[discriminate Mk|].
pose proof(Ye5 _ _ _ _(proj1 Mm)Edge)as Cu.
inversion Edge;subst.
- pose proof(YaT _ _ sender_closed _ _ _ _ Cu sender_skip_expansion Rest);congruence.
- match goal with Run:evaluate(_,m)=(None,u)|-_=>rename Run into E end.
destruct(YcW m u None(strlit "extend_memory")[YZ8]E)as(b & ls & rt & rv & y & Enter & Body & Frame & _).
pose proof Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Found)as ->.
set(en:=set_locals ls(dec_clock m))in *.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Rc.
destruct(YgN YbU _ _ _ _ _ _(strlit "extend_memory")[YZ8]Reach Rc(conj eq_refl eq_refl))as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YMU m q _ _ _ ls rt Hq Enter))as Hit.
destruct(Yrr start en C Hit)as(amount & Arg & Small).
destruct(YoQ en y ev rec amount rv Mm Fe Gap Ba Bf Sx Arg Small Body)as(_ & _ & _ & Keys & High & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Y:Y57 m y ev).
{ refine(conj D(conj B(conj _ _))).
- intros k In;apply Keys;cbn in In|-*;tauto.
- intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply Yab3;lia|apply Yab3;lia]. }
assert(V:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact(proj1 P)).
pose proof(Ygww m ev y u Frame(conj V Y))as Pu.
destruct(YcA2 op Op)as(_ & _ & Spine & _ & Check).
destruct(YfW _ _ _ _ _(Qadi.binding_spine_path sender_site Yalh sender_closed _
Spine u x site Cu Rest Mk))as(t & Run & Same).
pose proof(YP _ _ _ _ E Mm)as Mu.
destruct(YjXf m ev _ u t Fe Mu Pu Check Run)as(_ & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yaa1 m t x ev W);apply(YQL t x ev(eq_sym Same)).
+ rewrite Dom,(proj2(path_mapped _ _ _ _ Mu Rest)),(proj2 Mu);reflexivity.
+ rewrite Byte;exact(QNI.reached_byte_order _ _ _ _ Rest).
Qed.
End Qc6m.

Module QcLe.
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
Import Qi7 QaA Qbe Qkh QbOH Qaf6 Qas QT QX0 QU Qa4g Qan Qap0 Qaj Qhk QMX QQ QbZ Qa6 Qsk Qn5 Q0P QTy Qab QFb Qai QJ Qaa QKX QaG QaR QKO QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YjS0 input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n YF<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm & Ro)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yaa4 en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.

Lemma YjSP input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
YeG en z bs tx msg fence first.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
intros owns Rt.
set(O:=fun b len=>owns b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yp6 en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(YiyH(Yh guestFn_get_account_optional)en en z key ret
bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M At)
(reached_root _ _)RM RO BsR TxR MsgR Kp Kb Ka
(YjS0 input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O D At U P Run Low Sponge P88)Run)
as(_ & ROz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.

Theorem Yd90 input ctxt initial k en t ret lower(ev sp:word 64)bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,Yah bs tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
Ya en(strlit "addr")key ->YdG en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n ev ->w2n sp<=w2n ev ->
YdG t bs pl rows n bo arr tx log builder msg fence first /\
Yk1 en t ev msg /\YeG en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM Sp Floor Bound.
destruct(YfL en bs tx key(proj2(proj2 RM))(or_introl(conj Hi Fit)))as(Kp & Kb).
pose proof(Yfpg input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Addr(proj1 RM))as(_ & Cell & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R & Cache & I).
pose proof(YdVv input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split;[apply(Yh2 y);assumption|].
pose proof(Qaa.Yn _ _ _ _ _ _ Visit At)as Hit.
destruct(YfL x bs tx key I(or_introl(conj Hi Fit)))as(Kx & Bx).
split.
- split;[exact Cell|].
intros a A;change(memory last a=memory en a).
rewrite(f_equal fst Data:memory last=memory u).
exact(YaXu input ctxt initial k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
Hit R Kx eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)).
- apply(YpL en y _ bs tx msg fence first).
+ apply(YpL en x y bs tx msg fence first).
* exact(proj2(YAN en x ev bs pl rows n bo arr tx log builder msg fence first(proj1 RM)
(YQL en x ev eq_refl eq_refl eq_refl))).
* exact(YjSP input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P B ltac:(lia)R Sponge key Kx Bx eq_refl).
+ intros owns R0;exists owns;split;[|auto].
lazymatch goal with |-YZ ?fin _ _ _ _ _ _=>apply(Ycua y fin bs tx msg fence first owns R0 Dom Byte)end.
* intros k0 _;change(FLOOKUP(globals last)k0=FLOOKUP(globals y)k0);rewrite(f_equal snd Data:globals last=globals u);reflexivity.
* intros a _;exact(f_equal(fun d=>fst d a)Data).
Qed.
End QcLe.

Module QcLf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa8H Qbe Qkh Q7M QyJ Qaf6 QbDr Qci Qas Qxq QT Qah Qpd Qkb Qax QCS Qce Qan QaK QZ Qap Qgx Qhk QNI QvG QsK QQ Qa6 Qab QcLe Qcb6 Qaez QaMl QFb Qcld QbTX Q8P Qadc Qai Qaf Qao QJ Qac Qag Qaa QN QG Qam Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Yme(Yey op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Section Transit.
Context(o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Definition YahK(x:S):=
YbPC x ev bs pl rows n bo arr tx log builder msg fence first /\
Yk1 o x ev msg /\YeG o x bs tx msg fence first.

Lemma Yffs(x y:S):YahK x ->
YbPC y ev bs pl rows n bo arr tx log builder msg fence first ->
Yk1 x y ev msg ->YeG x y bs tx msg fence first ->YahK y.
Proof.
intros(_ & C & R)I C' R';exact(conj I(conj(YpA o x y ev msg C C')(YpL o x y bs tx msg fence first R R'))).
Qed.

Lemma Yffr(x y:S):YahK x ->
YbPC y ev bs pl rows n bo arr tx log builder msg fence first ->
Y57 x y ev ->YahK y.
Proof.
intros J Y W;destruct(YAN x y ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(proj1 J)))W)as(C & R).
exact(Yffs x y J Y C R).
Qed.

Lemma YcEa(x y:S):YahK x ->Yx y=Yx x ->
memaddrs y=memaddrs x ->be y=be x ->YahK y.
Proof.
intros J E D B;apply(Yffr x y J);[|exact(YQL x y ev E D B)].
destruct(proj1 J)as(V & I);split;[rewrite(f_equal snd E:globals y=globals x);exact V|].
exact(Yh2 x y _ _ _ _ _ _ _ _ _ _ _ _ I E D B).
Qed.
Lemma Yffq(x y:S):Yl y=Yl x ->YahK x ->YahK y.
Proof.
intros E J;exact(YcEa x y J(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)).
Qed.
Lemma YhjY main(s t:S)allow:
YG ev ->mapped s ->YahK s ->fallthrough_check sender_leaf allow main=true ->
(forall site f args,allow f=true ->YJ site f args ->Ybx0 main s YahK site f args) ->
evaluate(main,s)=(None,t) ->YahK t.
Proof.
intros Fe M I Check Calls Run.
refine(YcmN main s YahK Yffq sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;apply(Yffr x y J).
+ exact(Yg4p ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store(proj1 J)E).
+ exact(YgwG ev Fe x y _ _ Store(proj1(proj1 J))E).
- pose proof(Ydf _(YbP 12)q Read x y None(YN _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(YcEa x y J Data D B).
Qed.

Lemma Yd2E x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
YG ev ->mapped x ->YahK x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->YahK y.
Proof.
intros K Fe M I Enter Run;apply(Yffr x y I).
- exact(Yk6z ev bs pl rows n bo arr tx log builder msg fence first Fe x y f args p ls rt rv K M(proj1 I)Enter Run).
- exact(YdJx ev Fe x y f args p ls rt rv K M(proj1(proj1 I))Enter Run).
Qed.
End Transit.

Theorem Yk6u input ctxt s0 k lower op(a u e z m:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YfD e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
reached(Yey op)e(Yauu op)z ->
YdG z bs pl rows n bo arr tx log builder msg fence first ->
scratch_below z rec ->w2n rec+104<=w2n ev ->reached(Yauu op)z(YbyQ op)m ->
YahK z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz(sp & Sp & Bound)Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))). }
destruct(YcA2 op Op)as(_ & Spine & _ & Check & _).
destruct(YfW _ _ _ _ _(QbDr.sequence_spine_path Yqw YbYJ expansion_closed _
Spine z m _(proj1 Mz)Rm eq_refl))as(t & Run & Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Initial:YahK z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]]. }
assert(T:YahK z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(YhjY z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V & I).
destruct(YgN Yqw _ _ _ _ _ _ _ _ At R Here)as(site & Rx & Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold Ye57 in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(YbP 12 f Read vs p ls rt Look(set_locals ls(dec_clock x))y _(proj1 Mx)Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy & _ & By & _).
exact(YcEa z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(Yd2E z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_introl Charge)Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(Yd2E z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv(or_intror State)Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(YVW op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(YrB a u e x y YbU _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty & Hit).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(F:Yl x=Yl z).
{ destruct Op as[->| ->].
- destruct(YgN Yqw _ _ _ _ _ _ _ _(reached_root(Yauu 241)z)R Here)as(w & Q & H).
apply(YalZ _ paid_alive_path _ _ _(proj1 Mz)Q).
destruct w;cbn[YJ]in H;try contradiction;destruct H as[-> _];reflexivity.
- pose proof(YaT _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];discriminate No. }
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal(@globals _ _)F:globals x=globals z);exact Sp. }
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yd90 input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Site Hit)U Saved Body Ty Floor(ev+n2w 240)%w Order
ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Addr
(Yfh x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)Spx L ltac:(lia))as(Iy & C & Reg).
refine(Yffs z ev bs pl rows n bo arr tx log builder msg fence first en y
(Yffq z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J)_ C Reg).
split;[rewrite(Y3F en y _(proj1 Mx)Body _(or_introl eq_refl));exact V|exact Iy]. }
apply(YcEa z ev bs pl rows n bo arr tx log builder msg fence first t m T(eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(QNI.reached_byte_order _ _ _ _ Rm).
Qed.
End QcLf.

Module QcLg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qaa3 Q7M QyJ Qa5z Qaf6 Qalb QR9 Qxq Qcj QT Qpd Qkb QSQ Qax Qb8 QTI Qan QaK Qap QCX Qgx QbQ QaN Qhk Q71 Qbi QZh QvG Qte QWe QpV QsK QQ QbZ Qa6 QOR Qab QbAe Qcb6 Qaez Qcle QaMl Qcwb Q2s QaB4 QFb Qc6m Qclf QbTX Qadc QcLf Qai Qaf Qao QJ Qac Qag Qaa QN QG Qet Qam QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ygzw input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
reached QG.entry_call start(Yh(Yaz op))e ->
reached(Yey op)e site x ->lower<=clock x ->
forallb(YaE mark allow)(functions guestAst)=true ->
route_to YbGt mark allow(Yey op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->
mark site=true ->mark(paid_tail op)=false ->w2n rec<=w2n ev ->
exists z,reached(Yey op)e(Yauu op)z /\reached(Yauu op)z site x /\
scratch_below z rec /\YdG z bs pl rows n bo arr tx log builder msg fence first /\
exists prior,reached(Yey op)e(paid_tail op)prior /\lower<=clock prior /\
YdG prior bs pl rows n bo arr tx log builder msg fence first /\
Yk1 prior z ev msg /\YeG prior z bs tx msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route & Ok)Mark No Gap.
destruct(Yahy YbGt mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s & Price & Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & Edge & Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Ybh6 op Op)in Edge;unfold YapV in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;
pose proof(YaT _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs & _ & L & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YJ(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Ybh6 op Op);split;reflexivity).
destruct(YgN YbU _ _ _ _ _ _ _ _ Reach Price Here)as(a & R & Call).
pose proof(YaH _ _ _ _ Rest)as Bound.
pose proof(YaH _ _ _ _(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(YiEl input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _
D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as((sp & Sp & BoundSp) & Ix & key & Addr & Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_ =>
change(clock x<=clock y)in Bound;
pose proof(YcWB input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;
split;[exists sp;split;[exact(YcmA(set_locals ls(dec_clock s))y sp rv Ms Sp B)|exact BoundSp]|];
split;[apply(Yfh y);[reflexivity|exact Iy]|];
exists s;split;[exact Price|split;[lia|split;[exact(Yfh(set_locals ls(dec_clock s))s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)|]]];
pose proof Fr as(FloorEv & _);
destruct(YfWj input ctxt s0 k _ y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first key D
(reached_child _ _ _ _ _ _ R(YMU s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B Sp ltac:(lia)FloorEv)as(Cells & Reg);
split;[exact Cells|];
lazymatch goal with |-YeG _ ?fin _ _ _ _ _=>
apply(Yt6 s y fin bs tx msg fence first eq_refl)
end;
intros owns Rt;exact(Reg owns(YgR s(set_locals ls(dec_clock s))_ _ _ _ _ _ eq_refl Rt))
end.
Qed.
Lemma Yj3e input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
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
Yab a ev ->reached(Yey op)e site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
YdG x bs pl rows n bo arr tx log builder msg fence first /\
exists z,reached(Yey op)e(paid_tail op)z /\lower<=clock z /\
YdG z bs pl rows n bo arr tx log builder msg fence first /\
Yk1 z x ev msg /\YeG z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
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
destruct(Ygzw input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site Yalh
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx sender_closed(sender_code_path op Op)Mk
ltac:(rewrite(Ybh6 op Op);reflexivity)ltac:(lia))as(z & Rz & Tail & Scratch & Iz & prior & Rp & Tp & Ip & Cp & Reg).
destruct(Yahy Yqw sender_site Yalh sender_closed _ _(proj1(YcA2 op Op))
z x site(YN _ _(proj1 M)_ _ Rz)Tail Mk)as(m & Rm & Rest).
pose proof(Yk6u input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order(proj1 J)Rz Iz Scratch Gap Rm)as(Im & C1 & R1).
pose proof(Yn _ _ _ _ _ _ Rz Rm)as Am.

assert(Bank:rjbL e ev rec m).
{
refine(YfVQ op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal(@Yx _)En:Yx e=Yx a)as E.
split;[exact(conj(Yei a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(Yej a e ev E Pb)|exact(proj1(proj1 J))]. }
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YalJ input ctxt s0 k lower a u e e ev rec YbU _ q av D U Saved Site Rd DRun Low Fe Gap Call
(fun y b ls rt R Enter=>Ybia input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)). }
apply orb_true_iff in W as[W|Al].
- exact(Yb5I input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+ exact(YePg input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av
D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+ intros y b ls rt r t R;pose proof(YaT _ _ alive_closed _ _ _ _(proj1 M)cc_no_alive R)as No.
destruct q;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];discriminate No.
}
split.
- exact(Yg32 op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(Yg33 op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site(evaluate_decls_functions _ guestAst s0 D)
(Yn _ _ _ _ _ _ Site Rd)Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(YAN m x ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2 Im))W)as(C2 & R2).
exact(conj(YpA prior z x ev msg Cp(YpA z m x ev msg C1 C2))
(YpL prior z x bs tx msg fence first Reg(YpL z m x bs tx msg fence first R1 R2))).
Qed.
End QcLg.

Module Qc6n.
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
Import QbtI Qbe QaB QY Qpd QU QGP Qbd QZ Qap QbqW QQ Qat Qv3 Qab QblV QFb QJ Qac Qag Qad QeK Qae.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import HostMemory.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Theorem YkPI(s t:St)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,Yo s hp /\ aligned 3 hp /\w2n hp+24<=w2n stop /\Yo u stop /\
YWS s u ev bs tx msg fence first /\P u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp & fp & top & (Ptr & _) & Ord) & _).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(YQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yaa hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(YaB(copy_twenty name src)rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(YP _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Copy)as(Names & Globals & Kept).
set(stop:=Yaa hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Fresh:P u).
{ apply(YdwR s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yaa;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }

exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|]]]].
split.
- assert(Old:forall q,w2n q+8<=w2n hp ->memory u q=memory s q).
{ intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem). }
split.
+ split.
* destruct Live as(_ & _ & _ & _ & a & b & (h & _ & _ & _ & H & _ & _ & _ & _ & _ & Msg & Fit & _) & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|right].
change(w2n stop<=scratchStart)in Limit;pose proof(proj1 Ev);lia.
+ intros owns R;exists owns;split;[|auto].
apply(YsX s u bs tx msg fence first owns hp stop R).
constructor;[exact Ptr|exact S|unfold stop,Yaa;apply aligned_align|lia|apply Keys;discriminate|apply Keys;discriminate|exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]].
Qed.
Theorem Yipp(s t:St)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YG ev ->YG root ->
let P:=fun u=>YfD u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z /\YWS s z ev bs tx msg fence first) ->YWS s t ev bs tx msg fence first.
Proof.
intros M Ev Root P Live Run Code.
set(Q:=fun x=>P x /\YWS s x ev bs tx msg fence first).
assert(Same:forall x y:St,Yl y=Yl x ->Q x ->Q y).
{ intros x y E(Px & W);split;[|exact(YGF s x y ev bs tx msg fence first W(pass_frame x y ev bs tx msg fence first E))];apply(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]. }
assert(Read:forall p x y r,mapped x ->Q x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->Q y).
{ intros p x y r Mx(Px & W)Check E. pose proof(Ydf _(YbP 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);split;[exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px)|].
destruct Px as(_ & _ & _ & _ & a & b & R & _).
exact(YGF s x y ev bs tx msg fence first W(YAN x y ev bs pl rows n bo arr tx log builder msg fence first R(YQL x y ev G D B))). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YaUd,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoT _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:Q z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
cut(Q t);[intros H;exact(proj2 H)|].
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(YP _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]Ybc6,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(YbP 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
destruct(Same z mid eq_refl Pz)as(Pmid & Wmid).
assert(Py:Q y).
{ split;[exact(Ynw mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B Pmid)|].
destruct Pmid as(_ & _ & _ & _ & a & b0 & R & _).
exact(YGF s mid y ev bs tx msg fence first Wmid(YAN mid y ev bs pl rows n bo arr tx log builder msg fence first R(YQL mid y ev Ec D B))). }
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(YP _ _ _ _ Validate Mm).
assert(Pg:Q gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YQj Ybc5,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQj,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YQj gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YQj gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YP _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YkPI after fin(strlit "da")YbpK Yai6 ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root(proj1 Pa)Decision)
as(hp & stop & u & out & _ & _ & _ & _ & Wu & Pu & R & RunQ & Eq).
apply(Same out fin Eq);exact(Read Yai6 u out _(path_mapped _ _ _ _ Ma R) (conj Pu(YGF s after u ev bs tx msg fence first(proj2 Pa)Wu)) (proj2(proj2 delegation_readers))RunQ).
Qed.
End Qc6n.

Module QcLh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qa25 QyJ Qa5z Qaf6 Qalb Qatm QR9 Qxq Qcj QT Qpd QU Qkb QXl QGP Qbd QSQ Qax Qb8 Qan QaK QZ Qap QCX Qgx QbQ QaN Qhk Qbi Qte QWe QaB3 QsK QKZ QQ QbZ Qa6 Qab QcLg Qcb6 Qaez QbPx Qcwb QblV Qc6n Qai Q1s Q7D Qan0 Qao QJ Qac Qag Qaa QN QG Qy8 Qam QS2 Qjh Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ykfr op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args:
(op=241 \/op=242) ->mapped mid ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
YfD mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YdG mid bs pl rows n bo arr tx log builder msg fence first ->
Yabg mid ev val ->YasA mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price(paid_tail op))mid site x ->YJ site(strlit "ext_code_of")args ->
YWS mid x ev bs tx msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply YaS. }
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(YRL,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YP _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Yako _ _ _ _(proj1(proj2(Yaa7 op Op)))Mu R Mark)as(-> & ->).
apply(YGF mid g u ev bs tx msg fence first(pass_frame mid g ev bs tx msg fence first eq_refl)).
exact(Ykgl g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)
(Ynw mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(YTC mid g _ _ eq_refl Placed)Dl(Project 1)Gate).
Qed.

Lemma YjeF input ctxt s0 k lower(en y:S)ev rec bs pl rows n bo arr tx log builder msg fence first orig rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yiu en ->lower<=clock y ->mapped en ->YG ev ->w2n rec<=w2n ev ->
w2n YF<=w2n bs ->Yah bs tx ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P en ->YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")orig ->YdQ en bs tx orig ->
evaluate(Yiu,en)=(Some(panSem.Return rv),y) ->
(forall b ls rt val z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->P z) ->
YWS en y ev bs tx msg fence first.
Proof.
intros D start U Saved Root Low M Fr Gap Floor Order P Live Ix A Key Call Inner.
refine(Yipp en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv M Fr Fr Live Call _).
intros b ls rt val z Enter Run;split;[exact(Inner b ls rt val z Enter Run)|].
pose proof Enter as(vs & _ & Found & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fc Found)as ->.
set(v:=set_locals ls(dec_clock en))in *.
assert(Path:reached Yiu en(Yh guestFn_ext_code_of)v).
{ eapply reached_child;[apply reached_root|unfold Yiu;econstructor;exact Enter]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ Path Call Run)as Time.
destruct(YcPK en bs pl rows n bo arr tx log builder msg fence first _ orig _ ls rt M Floor Order Ix A Key Enter)as(Rt & target & Addr & Loc).
destruct(Ye7b en ev rec bs pl rows n bo arr tx log builder msg fence first Live)as(sp & Sp & Bound).
exact(YGF en v z ev bs tx msg fence first(pass_frame en v ev bs tx msg fence first eq_refl)
(YfWj input ctxt s0 k v z val lower ev sp bs pl rows n bo arr tx log builder msg fence first target D
(Yn _ _ _ _ _ _ Root Path)U Saved ltac:(lia)Floor Rt Order Addr Loc Run Sp ltac:(lia) (proj1 Fr))).
Qed.
Lemma YgAn input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->YG ev ->w2n YF<=w2n bs ->Yah bs tx ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(Ygx op)(ev+n2w 240)%w ->
YrM(Yey op)z P ->
reached(Yey op)z(YaCU op)s ->
(forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Ygx op)]Yiu ls rt ->
reached QG.entry_call start Yiu(set_locals ls(dec_clock s))) ->
reached(YaCU op)s site x ->lower<=clock x ->
YJ site(strlit "ext_code_of")[Var Local(strlit "code_address")] ->w2n rec<=w2n ev ->
YWS s x ev bs tx msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Gap.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YaCU,price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:Ya en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(Yh2 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Yako _ _ _ _(proj1(YauH 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_ & Bad);discriminate Bad.
- match goal with R:evaluate(Yiu,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(Ynw x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

pose proof(YaH _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(Ya3E en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;
pose proof(YaUD en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;
destruct(YcWD input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
pose proof(YjeF input ctxt s0 k lower en y ev rec bs pl rows n bo arr tx log builder msg fence first orig rv D U Saved
(Real _ _ Enter)ltac:(lia)Ms Fr Gap Floor Order(Same s en eq_refl Live)Ien Aen(or_introl Range)Call Inner)as Pass;
refine(YGF s en x ev bs tx msg fence first(pass_frame s en ev bs tx msg fence first eq_refl)
(YGF en y x ev bs tx msg fence first Pass(YGF y mid x ev bs tx msg fence first
(pass_frame y mid ev bs tx msg fence first eq_refl)_)));
refine(Ykfr op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site[Var Local(strlit "code_address")]
Op(YP _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py)
(Yh2 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(YTC y mid ev rv eq_refl Placed)(YaJt y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma Yj3g input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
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
Yab a ev ->reached(Yey op)e site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
YdG x bs pl rows n bo arr tx log builder msg fence first /\
exists z,reached(Yey op)e(YaCU op)z /\lower<=clock z /\
YdG z bs pl rows n bo arr tx log builder msg fence first /\
Yk1 z x ev msg /\YeG z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

destruct(Yj3e input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result & mid & Path & Time & Im & Pass).
split;[exact Result|].
assert(Call:YJ(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Ybh6 op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(Ybh6 op Op);reflexivity).
destruct(Yahy price_site price_leaf YZ3 price_leaf_closed _ _(proj1(Yaa7 op Op))
e mid _(proj1 M)Path Mark)as(s & Price & Tail).
destruct(Yaxf op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live & Is & _) & Orig).
exists s;split;[exact Price|split;[pose proof(YaH _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(YGF s mid x ev bs tx msg fence first _ Pass).
refine(YgAn input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _
D U Saved Op(path_mapped _ _ _ _ M Price)Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(YgN YbU _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Ygx op)]Rd Price(conj eq_refl eq_refl))as(q & R & H).
exact(Yn _ _ _ _ _ _ Site(reached_child _ _ _ _ _ _ R(YMU s q _ _ _ l ty H Enter))).
Qed.
End QcLh.

Module QaeA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qh1 Qa25 QyJ QayT QR9 QanJ Qcj QT Qpd QU QSQ Qax Qb8 QaK Qap QCX QaE Qgx QbQ Qhk Qbi Qte QQ QQy Qgf Qamd QblV Qcwa QFb QcLh Qai Qan0 Qrq Qao QJ Qac Qag Qaa QN QG QeN Qy8 Qam QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhJ5(s t:S)key f args ev cost:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
Yw5 s t key f args ->Y57 s t ev.
Proof.
intros Price M Fr Ev Bind.
destruct Bind as(vs & p & ls & sh & val & z & Args & Look & Run & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).

assert(Frame:globals z=globals s /\forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory z a=memory s a).
{ unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YBw en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read).
destruct(YDF en z ev sp val Ev Read Run)as(Gl & _ & Mem).
split;[exact Gl|intros a A;apply Mem;exact(YbLe ev Fr a 16 A ltac:(lia))].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ywr en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl & Mem).
split;[exact Gl|intros a A;apply Mem;destruct A;[left;lia|right;lia]]. }
destruct Frame as(G & Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
refine(conj Dom(conj End(conj _ Keep))).
intros k In;change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);now rewrite G.
Qed.

Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaE m ax)(functions guestAst)=true.
 
Lemma Ykfn ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:
YG ev ->YG root ->(root=ev \/w2n ev+280<=w2n root) ->
forall p cut(s u:S)q bound,
nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->
YlM s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->
exists z,reached p s cut z /\reached cut z q u /\mapped z /\
YlM z ev rec root bs pl rows n0 bo arr tx log builder msg fence first /\
YWS s z ev bs tx msg fence first /\
(scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as <-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
split;[apply pass_frame;reflexivity|cbn[scanned_to];exact Prev].
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(Yrh _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yi)by exact C.
pose proof(YaT m ax closed _ _ _ _ Ce Off More);congruence.
+ lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>
lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>
assert(Bind:Yw5 s(set_var k val(set_locals(locals s)z0))k f args)
by(destruct E as(vs & A & L & _);exists vs,b,ls,rt,val,z0;auto);
pose proof(YP _ _ _ _ B M)as Mu;
pose proof(YeXe s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;
pose proof(YYa s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;
pose proof(proj1 Ps)as(_ & _ & Stack & _);
pose proof(Ya2o key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;
destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YbAf key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z & Path & Last & Mz & Pz & PassZ & Kz);
exists z;split;[exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];
split;[|cbn[scanned_to];rewrite Price;exact Kz];
exact(YGF s(set_var k val(set_locals(locals s)z0))z ev bs tx msg fence first
(YAN s _ ev bs pl rows n0 bo arr tx log builder msg fence first(proj1(proj1(proj2 Ps)))
(YhJ5 s _ k f args ev cost Price M Fe(proj1 Stack)Bind))PassZ)
end end.
Qed.
End PriceReach.
Theorem YgAl op(e x:S)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YG ev ->
let J:=fun u=>YlM u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(Yey op)e goal x ->price_site goal=true ->
YWS e x ev bs tx msg fence first.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YaVF op Op)as(Cut & _ & Sc & _).
destruct(YgAm op Op)as(Scan & Check).
destruct(Ykfn price_site outside_price(Ygx op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)
_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)
as(z & Rz & Rs & Mz & Pz & PassZ & Kz).
apply(YGF e z x ev bs tx msg fence first PassZ).
exact(Yktc op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz(Kz Sc)Rs Mk).
Qed.

Lemma Yasm input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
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
Yab a ev ->reached(Yey op)e site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
YdG x bs pl rows n bo arr tx log builder msg fence first /\
YWS a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

destruct(Yj3g input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result & mid & Path & Time & Im & Pass).
split;[exact Result|].
apply(YGF a e x ev bs tx msg fence first(pass_frame a e ev bs tx msg fence first En)).
exact(YGF e mid x ev bs tx msg fence first
(YgAl op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl)Pass).
Qed.
End QaeA.

Module Qv4.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QeD QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 
Definition YbVk(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
Yqc(dec_clock x).

Lemma Ydoy start lower:YbVk start lower ->YefB start lower.
Proof.
intros Core head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op
bs pl rows n bo arr tx log builder msg fence first
(ev & rec & r & t & Fr & Lo & Gap & Stack & RM & Rows & Links).
exact(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first RM
(Core head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op)).
Qed.

 
Lemma YaRz(s:state 64 HostMemory.HostMemory)ev rec msg bs pl rows n bo arr tx log builder other fence first:
YlD bs pl rows n bo arr tx log builder other fence first s ->
Yaw s ev rec ->Ybf s ev msg ->
YbW s msg 152 /\YbW s msg 160.
Proof.
intros(e & r & a & b & Fr & Lo & Gap & Stack & _ & (hp & Rows) & _)Ex L.
pose proof(proj1 Stack)as E;pose proof(proj1(proj1 Ex))as E2;unfold YD in E,E2;rewrite E2 in E;injection E as <-.
exact(YC2 s hp ev a b msg Rows L).
Qed.

Definition YcAR(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
Yak a bs pl rows n bo arr tx log builder msg fence first /\
Ybf a ev msg /\Ycx bs tx msg fence first x ev.

Import QxO.
Theorem Yg3q input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbVk start lower ->Ymi start lower ->
YcAR start lower ->
YdRe start lower(fun v=>v=242) (fun a z _=>YanH a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yan=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
(or_intror E242)ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match Yivf start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok | or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YalJ input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Ya7U input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YGF x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(YKb 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yb5I input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.

Theorem Yk5h input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbVk start lower ->Ymi start lower ->
YcAR start lower ->YcIj start lower ->Yeb8 start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 P2 Arena.
destruct(N.eq_dec(w2n op)242)as[E242|N242].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun H=>False_ind _(N242 H))P2 Arena). }
destruct(classic(exists z,YanH a z /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44(fun _=>Lz)P2 Arena). }
apply(YaNB start x y u pc Bx Run Ey P2).
exact(Yg3q input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E242 NLz).
Qed.

Theorem Yg3p input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbVk start lower ->Ymi start lower ->
YcAR start lower ->
YdRe start lower(fun v=>v=241) (fun a z _=>YanG a z).
Proof.
intros D start U P B AWH GS.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yan=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
(or_introl E241)ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YfQp start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
_ Body with or_introl ok=>ok | or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YPA input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YalJ input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Ya7U input ctxt s0 k lower a u e e ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YGF x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(YKb 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YePg input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yb5I input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.

Theorem selected_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbVk start lower ->Ymi start lower ->
YcAR start lower ->YcIk start lower ->YcIj start lower.
Proof.
intros D start U P B AWH GS Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YanG a z /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(YaNB start x y u pc Bx Run Ey P2).
exact(Yg3p input ctxt s0 k lower D U P B AWH GS head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E241 NLz).
Qed.
End Qv4.

Module QbnU.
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
Import ffi.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.



Import words alignment.
Import option.
Import ZArith.
Import Classical.

Import ListNotations.
Import QbL Qom QT Qax Qap QbV QFC Qbu QaiY QBF QUu QpV QxX QQ QjR Qat Qab Qao QJ Qbv QN Qact Qae.
Open Scope N_scope.
Definition creation_setup f:=Ydv YhZ f ||bool_decide(f=strlit "get_account").
Definition YifE(q:prog 64):=match q with
|panLang.Call _ f _|DecCall _ _ f _ _=>creation_setup f && negb(bool_decide(f=strlit "extend_memory")) && negb(bool_decide(f=strlit "get_account"))
|_=>false end.
Definition Yigs:=Eval vm_compute in grow_bad YifE[]20.




Definition creation_prefix(double:bool):=before_mark YiY(Yh(if double then guestFn_op_create2 else guestFn_op_create)).


Local Opaque Yi guestAst evaluate Yigs.
End QbnU.

Module Qv7.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QeD QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 

Import Qv4 QbnU Qke QahJ Q7p QUu Qb8 Qj9 Qsb QQ.
Definition Ye1(d:bool):=Yh(if d then guestFn_op_create2 else guestFn_op_create).
Definition creation_writers(d:bool) {F}(e:state 64 F)ev rec:=
(d=false ->forall site args,YJ site(strlit "get_account")args ->
YcC(creation_prefix d)e(rjbL e ev rec)site(strlit "get_account")args) /\
(forall site f args,(if d then YbWR f else YbWU f)=true ->f<>strlit "alloc" ->YJ site f args ->
YcC(creation_prefix d)e(rjbL e ev rec)site f args) /\
(forall en,reached(Ye1 d)e Yby en ->Ybr6 e ev rec en) /\
(forall u2 last2 exn,reached(Ye1 d)e YcN u2 ->qbb e ev rec u2 ->
evaluate(YcN,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2).
End Qv7.

Module Qamg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLy QVK Qadi Qke Qax QbV Qbu Qch Qbp Qao QJ Qac QN Qv7 Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Definition YcnX(q:prog 64):=match q with
|Seq(If _(Raise _ _)panLang.Skip) (Dec k _ _ _) =>bool_decide(k=strlit "call_data")
|_=>false end.
Definition Ydxu f:=bool_decide(f=strlit "generic_create").
Definition YaOd(q:prog 64):=match q with
|DecCall _ _ f _ _|panLang.Call _ f _=>Ydxu f
|_=>false end.
Definition YiVr:=Eval vm_compute in grow_bad YaOd[]20.
Definition Ydxs f:=negb(Ydv YiVr f).

Example generic_origin_tables:
forallb(YqF YcnX Ydxu)(functions guestAst)=true /\
forallb(YaE(YhI YcnX(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(YaE YaOd Ydxs)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example generic_op_shape d:
excludes_site(YhI YcnX(fun _=>false))(fun _=>true)(Ye1 d)=true /\
YcnX(Ye1 d)=false /\
checked_binding_spine YaOd Ydxs(Ye1 d)=true /\
before_mark YaOd(Ye1 d)=QLy.creation_prefix d.
Proof. destruct d;vm_compute;repeat split;reflexivity. Qed.

Lemma YVX d(e en:S):
code e=Yi ->reached(Ye1 d)e Yby en ->
exists pre,evaluate(QLy.creation_prefix d,e)=(None,pre) /\Yl en=Yl pre.
Proof.
intros C R.
destruct generic_origin_tables as(D & Par & Closed).
destruct(generic_op_shape d)as(Safe & Off & Spine & Cut).
destruct(Ygb YcnX(fun _=>false)Ydxu D Par
(Ye1 d)e en Yby C Safe Off R eq_refl)as(q & x & At & Edge & [Bad|(f & args & ls & rt & N & Here & Enter & ->)]).
{ discriminate Bad. }
assert(Mark:YaOd q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact N. }
pose proof(binding_spine_path YaOd Ydxs Closed _ Spine e x q C At Mark)as Path.
destruct(Yz9 _ _ _ _ _ Path)as(pre & Run & Frame).
rewrite Cut in Run;exists pre;split;[exact Run|exact(eq_sym Frame)].
Qed.
End Qamg.

Module QdFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLy QVK Qadi Qke Qax QbV Qbu Qch Qbp Qao QJ Qac QN Qv7 Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.


Import Qamg Q0F QUu QaM Q7G QcHp Qa5y Qaxv QU Qad Qae Qab QQ.
Import ListNotations.

Lemma YiVq target(u:S)p s:
caller_path YaOd target u p s ->YiY target=true ->
caller_path YiY target u p s.
Proof.
intros P On.
assert(Off:forall q,YaOd q=false ->YiY q=false)by(intros q;destruct q;cbn;auto).
induction P as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- apply at_mark;exact On.
- eapply after_dec;[exact(Off _ Mk)|exact Ev|exact Sh|exact IH].
- eapply after_seq;[exact(Off _ Mk)|exact Ev|exact IH].
- eapply after_bind;first[exact(Off _ Mk)|eassumption|reflexivity].
Qed.

Lemma YhBE d(e en:S):
mapped e ->reached(Ye1 d)e Yby en ->
exists u prior ca,caller_path YiY(YBE d)u(creation_body d)e /\
evaluate(creation_cut true d,e)=(None,prior) /\Yo prior ca /\
(w2n ca<=w2n Yy ->w2n ca+24<=w2n(Yaa ca(n2w 24))) /\
Ya en(strlit "contract_address")ca.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct generic_origin_tables as(D & Par & Closed).
destruct(generic_op_shape d)as(Safe & Off & Spine & Cut).
destruct(Ygb YcnX(fun _=>false)Ydxu D Par
(Ye1 d)e en Yby C Safe Off R eq_refl)as(q & x & At & Edge & [Bad|(f & args & ls & rt & N & Here & Enter & ->)]).
{ discriminate Bad. }
assert(Mark:YaOd q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];exact N. }
pose proof(binding_spine_path YaOd Ydxs Closed _ Spine e x q C At Mark)as Path.

assert(First:first_mark YaOd(Ye1 d)=Some(YBE d))by(destruct d;vm_compute;reflexivity).
pose proof(YboG _ _ _ _ _ Path)as Fst;rewrite First in Fst;injection Fst as <-.
destruct Here as[Ef Ea];subst f args.
pose proof(YiVq _ _ _ _ Path eq_refl)as P.
destruct(Yefe e x d M P)as(y & z & ca & To & Hp & _ & _ & Room & Limit & _ & LocalKey & _).
destruct(Yz9 _ _ _ _ _ To)as(prior & E & Frame).
rewrite Yefd in E.
exists x,prior,ca;refine(conj P(conj E(conj _(conj Room _)))).
- unfold Yo;rewrite(f_equal globals Frame:globals prior=globals y);exact Hp.
- exact(YfGO x d ls rt ca(proj1(path_mapped _ _ _ _ M At))LocalKey Enter).
Qed.
End QdFD.

Module Qcwc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLy Q0F QcHr QbX6 Qaxv Qiu Qqa Qan QbY QUu QaM Qnq QQd QdL QQ Qbp Qgf QaR QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.

Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).


Import alignment.




Import QJ QdFD Qamg QhC QU QaG Qke Qv7 Qb9 Qac.
Theorem Yeah(h en:S)second bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Scratch h ->reached(Ye1 second)h Yby en ->
w2n YF<=w2n bs ->
(forall early prior,evaluate(creation_cut early second,h)=(None,prior) ->
Yak prior bs pl rows n bo arr tx log builder msg fence first) ->
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca.
Proof.
intros M ScratchH At Floor Tables.
destruct(YhBE second h en M At)as(u & prior & ca & Path & Cut & Hp & Room & Arg).
destruct(YVX second h en(proj1 M)At)as(pre & Exec & Entry).
pose proof(Tables false pre Exec)as Now.
pose proof(Tables true prior Cut)as(hp & old & fresh & warm & L).
pose proof(Yc7 prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_ & Al & Limit & BT & Th & Fm & Msg & Top & FH & _).
specialize(Room Limit).
destruct(Yeax h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New & Low & High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' & _ & B' & _).
pose proof Now as(endp & os & fs & ws & Pend & _ & Cap & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof(Yc7 pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YHe prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(Ysq prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(Yqk prior pre bs pl rows n bo arr tx log builder msg fence first ca
(Yaa ca(n2w 24))old fresh warm L New(Ymq ca _)ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.

destruct(Yb8Z prior pre bs pl rows n bo arr tx log builder msg fence first ca
(Yaa ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)as(Bot & Region).
exists ca;split;[exact Arg|].
exact(Yb2 pre en bs tx msg fence first ca(Ya1 pre en _ _ _ _ _ Entry)
(conj Al(conj Bot Region))).
Qed.
End Qcwc.

Module Qbcr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZi QaJh QaPZ QaPg Qadi Q44 Qke Qarq QZ Qap Qbu QaM Qbp QFb Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Local Abbreviation cut_body:=(before_mark gc_m1 Yby).
Example YdWj:checked_binding_spine account_mark YbBA cut_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ybdo(en x:S)site args:
code en=Yi ->reached cut_body en site x ->YJ site(strlit "get_account")args ->
caller_path account_mark sender_site x Yby en /\args=sender_args.
Proof.
intros C At Here.
assert(Mark:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(binding_spine_path account_mark YbBA YVq _ YdWj en x site C At Mark)as Path.
change(caller_path account_mark site x(before_mark gc_m1 Yby)en)in Path.
rewrite YbyT in Path|-*.
cbn[before_mark gc_m1 Yev6 sender_read size_guard]in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(YaMJ _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(YaMJ _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
destruct(YaMJ _ _ _ _ _ _ _ _ P3 eq_refl)as(m & E3 & S3 & P4).
destruct(YaMJ _ _ _ _ _ _ _ _ P4 eq_refl)as(v & E4 & S4 & Last).
assert(Ends:forall q z,caller_path account_mark site x q z ->account_mark q=true ->site=q /\x=z).
{ intros q z H On;inversion H;subst;try congruence;split;reflexivity. }
destruct(Ends _ _ Last eq_refl)as(-> & ->).
split.
- eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.
- exact(eq_sym(proj2 Here)).
Qed.

Lemma Yaqx(s t:S)ev:YG ev ->YHA s t ev ->Y57 s t ev.
Proof.
intros(Lo & Hi & _) (G & D & B & W).
refine(conj D(conj B(conj _ _))).
- intros k In;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbcr.

Module QbPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaVk QZi QaJh QaPZ QaPg QbzG Qkg Q44 Qke Qax Qarq QbV QaM QQ Qbp Qab QJ Qac QN Qact.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import ListNotations.
Definition Yazk(p:prog 64):bool:=
match p with Seq(panLang.Call _ f[Var Local k])_ =>
bool_decide(f=strlit "warm_address") && bool_decide(k=strlit "contract_address")
| _=>false end.
Definition YlK0:=Eval vm_compute in grow_bad Yazk[]20.
Definition YbA7 f:=negb(Ydv YlK0 f).
Example warming_closed:forallb(YaE Yazk YbA7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example warming_spine:checked_sequence_spine Yazk YbA7 Yby=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yhot(s w:S)k sh f args b:
caller_path Yazk Ygs w(DecCall k sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path Yazk Ygs w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;eassumption]. Qed.

Lemma warming_origin(en w:S):
mapped en ->reached Yby en Ygs w ->
exists x p ls rt rv z,caller_path account_mark sender_site x Yby en /\
QJ.entry_call x(strlit "get_account")sender_args p ls rt /\
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\Yl w=Yl z /\
FLOOKUP(locals w)(strlit "sender_address")=FLOOKUP(locals x)(strlit "sender_address").
Proof.
intros M At.
pose proof(sequence_spine_path Yazk YbA7 warming_closed Yby warming_spine en w Ygs(proj1 M)At eq_refl)as Path.
rewrite YbyT in Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(YaMJ _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(YaMJ _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qarq.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
destruct(YaMJ _ _ _ _ _ _ _ _ P3 eq_refl)as(m & E3 & S3 & P4).
destruct(YaMJ _ _ _ _ _ _ _ _ P4 eq_refl)as(v & E4 & S4 & Last).

set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in *.
assert(AtX:caller_path account_mark sender_site x Yby en).
{ rewrite YbyT;unfold x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
apply at_mark;reflexivity.

}
rewrite sender_binding in Last.
destruct(Yhot _ _ _ _ _ _ _ Last)as(p & ls & rt & rv & z & Enter & Run & Next).
exists x,p,ls,rt,rv,z;refine(conj AtX(conj Enter(conj Run _))).
rewrite YdnY in Next.
destruct(Yhot _ _ _ _ _ _ _ Next)as(b & l & ty & val & t & E & Call & Tail).
assert(Cx:code x=Yi)by exact(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ AtX))).
assert(Cz:code z=Yi).
{ destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & _ & _ & _ & _ & Code & _).
rewrite Code;exact Cx. }
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in *.
pose proof(YfF0 post t _ _ _ _ Cz E Call)as Frame.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qarq.path_seq _ _ _ _ _ _ Tail eq_refl)as(q & Branch & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YeZk _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-;split;[exact Frame|].
unfold post;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbPy.

Module QakI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL QZi QaE6 QeD Qb9 Qkg QY QT Qke QaY6 Qbcr QbPy QacO Qan QaK QZ QbF Qap QaE Qhk QvG QQ QbZ Qa6 Qab QFb Q3P QXQ Q8P Qai QJ Qac Qaa QN QG Qa7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Import QU QTN Qiu QbzG Qa5R QhC QajZ QmD.
Definition warm_sender(h:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first sp,
YG ev /\YD h ev /\Ybd h /\
YdG h bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first h ev /\
w2n YF<=w2n bs /\Yah bs tx /\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n ev /\
Yj h ev 168=Yj h msg 152.

Definition Y3S(h:S)ev bs tx msg fence first:=exists pl rows n bo arr log builder sp,
YG ev /\YD h ev /\Ybd h /\
YdG h bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first h ev /\
w2n YF<=w2n bs /\Yah bs tx /\
FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n ev /\
Yj h ev 168=Yj h msg 152.

Definition Y7y(s:S)ev bs tx msg fence first ca:=exists pl rows n bo arr log builder,
YG ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152 /\Yjr s msg 152 /\
Ya s(strlit "contract_address")ca /\Yb4 s bs tx msg fence first ca /\
YdG s bs pl rows n bo arr tx log builder msg fence first /\w2n YF<=w2n bs /\Yah bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender.

Theorem Yb35 input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped h ->Y3S h ev bs tx msg fence first ->reached Yby h Ygs w ->
YamA w ev /\
(forall ca,Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->
Yjr h msg 152 ->Y7y w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link)Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfh x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Yk7 bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(YafC input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(Yfh z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(YbW8 w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Yjr w msg 152).
{ apply(Y2w z w msg Frame);apply Linked;apply(Y2w x c msg eq_refl).
refine(YbA0 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ysn c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YD x ev);unfold YD;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yazk YbA7 warming_closed Yby warming_spine h w Ygs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YaiX(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb2 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb2 c z bs tx msg fence first ca Move
(Yb2 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YQl h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YJO c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+ split;[exact LoSp|split].
* unfold Ya;rewrite LocalSender;exact KeyAt.
* refine(Yk7 bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YHS input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Theorem YdPR input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped h ->Y3S h ev bs tx msg fence first ->reached Yby h Ygs w ->
YamA w ev /\
(forall ca,Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->
Yjr h msg 152 ->YaAw w ev).
Proof.
intros D start U P Site Rd Run Low M Sender Reach.
destruct(Yb35 input ctxt s0 k lower a u h w ev bs tx msg fence first
D U P Site Rd Run Low M Sender Reach)as(Row & Reads).
split;[exact Row|].
intros ca K C Tr.
destruct(Reads ca K C Tr)as(pl & rows & n & bo & arr & log & builder & Facts).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca;exact Facts.
Qed.
End QakI.

Module QbY4.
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
Import Qbe Qh1 Qbih QLy QHj Qxl QT Qnv QbuE QahJ Qkb Qan QcK QZ Qap QbV QbY QUu Qp1 QpV QxX QQ QjR QeV Qbp Qer Qab Qao QJ Qbv Qag QbA Qj6 QN QG Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YePM(start e:S)ev rec(second:bool):
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
YbY e Yc3 Yc2 YF ->
(second=false ->forall site args,YJ site(strlit "get_account")args ->
YcC(creation_prefix second)e(rjbL e ev rec)site(strlit "get_account")args) ->
YdX(creation_prefix second)e(rjbL e ev rec)(creation_prefix second).
Proof.
intros Cs Root M Fe Gap Layout Writers.
pose proof(YihE e ev rec second M Layout Fe Gap)as Pair.
set(o:=e).
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).

enough(Scan:forall n q,Yj7(pair_store second n)(effect_function(YadJ second)5)q=true ->
YdX(creation_prefix second)e Q q)by exact(Scan _ _(YePV second)).
intros n;induction n using lt_wf_ind.
intros stmt Check.
refine(Yzp(creation_prefix second)e Q T _(Yoq _ _ Q T(YadJ second)_ M 5)M(pair_store second n)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.

unfold YadJ in B;rewrite !orb_true_iff in B;destruct B as[[Core|Cr]|[Ex|Ga]].
4:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
exact(Writers Off site args Here x p ls rt r0 z At Ix Enter Body Fl). }
3:{ apply bool_decide_spec in Ex;subst f.
destruct(YgN YiY _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl). }
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold Yacu in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }

apply andb_true_iff in Core as[B Disabled];apply Bool.negb_true_iff in Disabled.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
6:congruence.
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].

- intros q Sp.
destruct(YqI q)eqn:L.
+ intros x r0 z At Ix Body Fl;destruct q;try discriminate L.
exact(YarP x z o ev rec _ _ r0 L Fe Gap Ix Body Fl).
+ destruct(YbLL _ _ _ Sp L)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End QbY4.

Module Qbbd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL QZi QaE6 QeD QT Qke QaQI Qbcr QbF Qap Qbu QaE Qhk QQ Qab QFb Q3P QXQ Q8P QUA QN Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition YdWi(h:S):=exists ev bs pl rows n bo arr tx log builder msg fence first,
YG ev /\YD h ev /\Ybd h /\
YdG h bs pl rows n bo arr tx log builder msg fence first /\
Ycx bs tx msg fence first h ev.

Lemma sender_runtime(h:S):mapped h ->YdWi h ->
YRN(before_mark gc_m1 Yby)h(strlit "get_account")Y4d.
Proof.
intros M(ev & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Fr & Ev & Emp & Idx & Target)
site args x p ls rt Here Route Enter.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ybdo h x site args(proj1 M)At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YPP x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End Qbbd.
