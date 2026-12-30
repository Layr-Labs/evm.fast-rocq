From Candidate Require Import ProofBatch0098 ProofBatch0094 ProofBatch0097 ProofBatch0089 ProofBatch0096 ProofBatch0099 ProofBatch0095 ProofBatch0075 ProofBatch0054 ProofBatch0009 ProofBatch0083 ProofBatch0000 ProofBatch0018 ProofBatch0070 ProofBatch0035 ProofBatch0027 ProofBatch0066 ProofBatch0016 ProofBatch0004 ProofBatch0006 ProofBatch0058 ProofBatch0001 ProofBatch0062 ProofBatch0084 ProofBatch0033 ProofBatch0036 ProofBatch0057 ProofBatch0055 ProofBatch0045 ProofBatch0080 ProofBatch0023 ProofBatch0042 ProofBatch0024 ProofBatch0014 ProofBatch0005 ProofBatch0015 ProofBatch0106 ProofBatch0022 ProofBatch0092 ProofBatch0037 ProofBatch0046 ProofBatch0082 ProofBatch0076 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0011 ProofBatch0026 ProofBatch0013 ProofBatch0086 ProofBatch0012 ProofBatch0073 ProofBatch0072 ProofBatch0056 ProofBatch0079 ProofBatch0105 ProofBatch0019 ProofBatch0067 ProofBatch0100 ProofBatch0047 ProofBatch0043 ProofBatch0028 ProofBatch0061 ProofBatch0091 ProofBatch0041 ProofBatch0063 ProofBatch0059 ProofBatch0078 ProofBatch0093 ProofBatch0090 ProofBatch0077 ProofBatch0081 ProofBatch0071 ProofBatch0103 ProofBatch0085 ProofBatch0044 ProofBatch0051 ProofBatch0088 ProofBatch0064 ProofBatch0060 ProofBatch0065 ProofBatch0101 ProofBatch0074 ProofBatch0052 ProofBatch0102 ProofBatch0038 ProofBatch0039 ProofBatch0030 ProofBatch0034 ProofBatch0104.
From Galette.cakeml.compiler.encoders.asm Require asm.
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
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qc2h.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qbrv QbX8 QbX5 QLy QaPg QbKc Qbru QbGM Q8v QJ3 QWp QarQ QSD Qaxv Qaw8 QeD QKJ Qa9H Qbua QaAU QUK Qvg Qadi Qas QY Q44 QT Qah QU Qkb Qau Qel Qb8 Qan QaK QZ Qap Qak QaE QbQ Qaj QaD Qhk QhE QawO QbY QUu Qbr Qkl QQ Qa6 QeV QOR Qab Qai Qao QJ Qac Qaa Qjr QN QG Qhz Qam Qaw.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbYw Qbgm.
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YigD input ctxt s0 k sys h ev rec lower kb a:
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
forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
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
destruct Mode as[Mode|(Al & _ & owns & R & Own)].
2:{ destruct(Y8T input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al
(ex_intro _ owns(conj(YgR x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_ & New & High).
exact High. }
assert(KeyArg:YdQ en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
exact(Yewn input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qc2h.

Module Qc2i.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QaeS Qcaz Qaf6 QWp QarQ Q6R Qbrt QSD QaeR Qalb QaaU QKJ Q8M QPW QaAU QaZ6 QUK QWK Qvg Qas Qxq QY QT Qkb QXl QGP Qb8 Qan Qap QbV Qbu QaE Qgx QbQ Qaj QaD Qbr QpV QdN Qkl QQ Qa6 QeV Qab Qai Qao QJ Qac Qag Qaa QN QG Qy8 Qam Qact Qaw Qa7.
Import Qbv QZ QaV.
Import QLy QUu.
Import Qaxv.
Import QhE Qel QDj.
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



Import QaPg Q0F Qbe Qp1 QjR Qxl Qer QahJ.
Definition Yewm f:=(Yx1 f &&negb(Ydv YhZ f)) ||Yacu f ||
bool_decide(f=strlit "extend_memory").
Definition Yfux:=before_mark account_mark(creation_body false).
Lemma YiV9:
Yj7(fun _=>false)(effect_function Yewm 5)Yfux=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YigB(start h pre:S)r ev rec watch:
code start=Yi ->
reached QG.entry_call start
(creation_body false)h ->
mapped h ->Yl h=Yl s ->
evaluate(Yfux,h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yel ev rec watch ->Yen ev rec watch ->cellP s ev rec watch(memory s watch) ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec watch pre /\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed.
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
set(Inv:=fun x=>Live ev rec a x /\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YdmK s bs tx msg fence first ev rec a Fr Gap Cls Hand
(fun x=>Links ev x /\Tables x /\Yk1 s x ev msg)Move h pre _ _(fun _=>false)_ r
YiV9 _ Mh _ _ InitH Run Flow).
- intros f B;unfold Yewm in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+ left;apply andb_true_iff in Core;exact(proj1 Core).
+ right;left;unfold Yacu in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+ apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|Bad]Here x p ls rt v z Visit(I0 & Rx)Enter Body Good;[|discriminate Bad].
assert(Name:f=strlit "extend_memory").
{ unfold Yewm in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
- unfold Yacu in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
- now apply bool_decide_spec in R. }
subst f.
{ destruct(YgN account_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(YpK s x z rec Rx);exact(Y1T start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

- intros q Bad;discriminate Bad.
Qed.
End Loss.
End Qc2i.

Module Qc2j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qbrv QbX8 QbX5 QLy QaPg QbKc Qbru QbGM Q8v QJ3 QWp QarQ QSD Qaxv Qaw8 QeD QKJ Qa9H Qbua QaAU QUK Qvg Qadi Qas QY Q44 QT Qah QU Qkb Qau Qel Qb8 Qan QaK QZ Qap Qak QaE QbQ Qaj QaD Qhk QhE QawO QbY QUu Qbr Qkl QQ Qa6 QeV QOR Qab Qai Qao QJ Qac Qaa Qjr QN QG Qhz Qam Qaw.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbYw Qbgm.
Import QaM Qag Qa7 Qc2h Qc2i Qa5y Q0F Q8v Qaxv QaPg QQM Qbu QVK QDj QaeS.
Definition YbER:=DecCall(strlit "a")One(strlit "get_account")[YRW](YS2 false).
Lemma YfJW {F} target(x:state 64 F)body h:
caller_path account_mark target x body h ->
prefix_target(fun p=>YiY p ||account_mark p) []body=Some target ->
YiY target=false ->
caller_path account_mark(before_mark YiY target)x(before_mark YiY body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YiY account_mark orb]in Test.
cbn[before_mark YiY];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target YiY account_mark orb]in Test.
destruct(_ && _)%bool in Test;[|discriminate].
cbn[before_mark YiY];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YiY(DecCall k sh f args q))eqn:C;[injection Test as <-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.

Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem YigF input ctxt s0 k sys h ev rec lower kb:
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
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->

Yab s ev ->Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
forall x p ls rt val z,caller_path account_mark YbER x(creation_body false)h ->
QJ.entry_call x(strlit "get_account")[YRW]p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
Live ev rec(ev+n2w 112)%w z /\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init x p ls rt val z Path Enter Run.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Yz9 _ _ _ _ _ Path)as(y & Eval & Same).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YigB s bs pl rows n bo arr tx log buf address msg fence first lo start h y None ev rec a
(proj1 M0)(Yn _ _ _ _ _ _ Sys Handler)Mh E Eval Logic.I Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed)
as(L & _).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After(f_equal(@Yx _) (eq_sym Same))(f_equal(@memaddrs 64 _)(eq_sym Same))(f_equal(@be 64 _)(eq_sym Same))L)as Lx.
pose proof(YfJW _ _ _ _ Path eq_refl eq_refl)as Cut.
split.
- refine(proj1(YbNc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls
(before_mark YiY YbER) [YRW]x p ls rt val z(conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run)).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
- refine(YigD s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls
(before_mark YiY YbER) [YRW]x p ls rt val z(conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
Qed.
End Loss.
End Qc2j.

Module QdxM.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Local Opaque evaluate Yi.

Import QdQ.
Definition YcMR(second:bool):exp 64:=
Op Add(panLang.Const(n2w 12000)::(if second then
[Panop Mul[panLang.Const(n2w 6);Var Local(strlit "w")];Panop Mul[panLang.Const(n2w 2);Var Local(strlit "w")]]
else[Panop Mul[panLang.Const(n2w 2);Var Local(strlit "w")]])).
Lemma YifG {F}(s:state 64 F)second w v:
Ya s(strlit "w")w ->w2n w<=576460752303423487 ->eval s(YcMR second)=Some v ->
exists fee,v=ValWord fee /\12000<=w2n fee.
Proof.
intros W Limit E;destruct second;cbn[YcMR eval extra.OPT_MMAP]in E;rewrite W in E.
- change(Some(ValWord(n2w 12000+(n2w 6*w+(n2w 2*w+n2w 0)))%w)=Some v)in E.
injection E as <-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+((6*w2n w)mod 18446744073709551616+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
- change(Some(ValWord(n2w 12000+(n2w 2*w+n2w 0))%w)=Some v)in E.
injection E as <-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
Qed.
End QdxM.

Module Qcbg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnr QbL QfI Q8c QdxM QbKt QbMD QboA QUt QbVY QY QT QU QgZ Qap QaE QdQ QaaC QUu QaM QQ Qab QaH QJ Qag Qaa QN Qay Qbh QgS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YalY(p:prog 64):bool:=
match p with
|Seq(panLang.Call _ f _)_ =>bool_decide(f=strlit "extend_memory")
|DecCall k _ _ _ _ =>bool_decide(k=strlit "salt")
|_=>false end.

Definition YbVK(early:bool):prog 64->bool:=if early then YalY else YiY.
Definition creation_charge second(tail:prog 64):=
DecCall(strlit "cost")One(strlit "add_sat")[YcMR second;RField 0(YG4 "x")]
(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "cost"])tail).
Lemma YifT {F} early target(s site:state 64 F)ev second w tail:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "w")w ->w2n w<=576460752303423487 ->
caller_path(YbVK early)target site(creation_charge second tail)s ->
exists next,caller_path(YbVK early)target site tail next /\
reached(creation_charge second tail)s tail next /\YD next ev /\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act A Limit Path.
pose proof(proj1 M)as C.
unfold creation_charge in Path.
destruct(Ya8q(YbVK early)target site s(strlit "cost")One(strlit "add_sat")
[YcMR second;RField 0(YG4 "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "cost"])tail)
ltac:(destruct early;reflexivity)Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(YsA 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;
destruct(eval s(YcMR second))as[v|]eqn:Base;[|discriminate Args].
destruct(YifG s second w v A Limit Base)as(access & -> & Lower).
destruct(eval s(RField 0(YG4 "x")))as[memory_cost|];[|discriminate Args];injection Args as <-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(Ybkq entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY |+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee & -> & Bound)end.
set(entry:=set_var(strlit "cost") (ValWord fee) (set_locals(locals s)mid))in *.

destruct(Y0Q _ _ _ _ _ _ More ltac:(destruct early;reflexivity))as(next & Charge & Rest).
destruct(YaQ YI(panLang.Call(Some(None,None))(strlit "charge_gas")[YG4 "cost"])entry)as(j & W).
destruct(YBG entry next _ _ j Charge W)as(args & sub & ls & sh & rv & paid & grade & V & Look & Pay & _ & -> & _).
assert(Need:Ya entry(strlit "cost")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

cbn[YG4 eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as <-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,Yagr in Look;injection Look as <- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YP _ _ _ _ Call M).
assert(E:YD mid ev)by(unfold YD;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in * end.
split.
- destruct(Yc5c _ _ _ Pay)as(e & before & Ptr & _ & Read).
change(YD mid e)in Ptr;unfold YD in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
destruct(YcK5 debit paid ev before fee rv E eq_refl Read Pay)as(_ & _ & _ & Gp).
change(YD paid ev);unfold YD;rewrite Gp;exact E.
- change(spendable paid ev+12000<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YaGa debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qbh.Ybh,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.

Definition Ydp3 second(tail:prog 64):=
DecCall(strlit "w")One(strlit "words_of")[YG4 "n"](creation_charge second tail).
Lemma YijS {F} early target(s site:state 64 F)ev second tail:
mapped s ->YG ev ->YD s ev ->
caller_path(YbVK early)target site(Ydp3 second tail)s ->
exists next,caller_path(YbVK early)target site tail next /\
reached(Ydp3 second tail)s tail next /\YD next ev /\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold Ydp3 in Path.
destruct(Ya8q(YbVK early)target site s(strlit "w")One(strlit "words_of")
[YG4 "n"](creation_charge second tail)ltac:(destruct early;reflexivity)Path)as(pc & ls & rt & val & mid & (vs & Args & D & _) & Call & More & Visit).
rewrite(proj1 M)in D.
pose proof(YbCj(strlit "words_of")eq_refl _ _ _ _ D(set_locals ls(dec_clock s))mid _(proj1 M)Call)as Read.
assert(Fn:FLOOKUP Yi(strlit "words_of")=Some([(strlit "n",One)],(Yh guestFn_words_of,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn D)as(n & -> & Arg & ->).
destruct(Yfj8(set_locals ls(dec_clock s))mid n val(proj1 M)Arg Call)as(w & -> & _ & Limit).
set(a:=set_var(strlit "w")(ValWord w)(set_locals(locals s)mid))in *.
assert(W:Ya a(strlit "w")w)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(Yx a=Yx s)in Read.
assert(E:YD a ev)by(unfold YD;rewrite(f_equal snd Read:globals a=globals s);exact Act).
destruct(YifT early target a site ev second w tail(path_mapped _ _ _ _ M Visit)Fr E W Limit More)as(next & Rest & Hit & On & Debit).
exists next;refine(conj Rest(conj(Yn _ _ _ _ _ _ Visit Hit)(conj On _))).
unfold spendable,Qbh.Ybh,Yj in Debit;rewrite(f_equal fst Read:memory a=memory s)in Debit;exact Debit.
Qed.
End Qcbg.

Module Qa5I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0F QU Q7G Qiu QUu QaM QQ Qbp Qab QJ QN Qad QQM Qae.
Import Qaxv QaJh QcHp Qke QVK QaPg Qac Qbu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import Qcbg.
Import Qh1 Qb3Y QaHY QbzZ QY QT Qnv QmM Qy3 QZ Qap QaE Qij QQ Qab QhY Qac QN Qbh QgS QeN.
Import Qaa Qbe QPh Qag Qbtc Qb3Z.
Definition YgGq f:=bool_decide(f=strlit "stack_pop") || arithmetic_reader 5 f.
Lemma Ykfx root(start:S)ev:mapped start ->YG ev ->
forall f,YgGq f=true ->Yc5d(Yau7 ev)root start f.
Proof.
intros M Fr f B;apply orb_true_iff in B as[Eq|Ar].
- apply bool_decide_spec in Eq;subst f;exact(YbKS root start ev(strlit "stack_pop")M Fr eq_refl).
- intros x args body ls rt z v(vs & Args & Look & _)At Body.
pose proof(proj1(path_mapped _ _ _ _ M At))as C;change(code x=Yi)in C;rewrite C in Look.
pose proof(YbP 5 f Ar _ _ _ _ Look(set_locals ls(dec_clock x))z _ C Body)as Read.
change(Yx z=Yx x)in Read.
change(Yau7 ev x z);unfold Yau7,YD,spendable,Qbh.Ybh,Yj.
rewrite(f_equal fst Read:memory z=memory x),(f_equal snd Read:globals z=globals x);intros;split;[assumption|reflexivity].
Qed.
Definition Ycea(p:prog 64):bool:=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "words_of")|_=>false end.
Definition YdNj second:=match first_mark Ycea(creation_body second)with Some p=>p|_=>panLang.Skip end.
Definition Y6g second:=match YdNj second with
|DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Import Qa8z QaFA.
Definition before_price second:=before_mark(fun p=>YalY p ||Ycea p)(creation_body second).
Lemma YkfG second:
first_mark(fun p=>YalY p ||Ycea p)(creation_body second)=Some(YdNj second) /\
Ycea(Y6g second)=false /\Ycea(YdNj second)=true /\
YdNj second=Ydp3 second(Y6g second).
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.

Theorem creation_charge_site(h u:S)second ev:
mapped h ->YG ev ->
caller_path YiY(YBE second)u(creation_body second)h ->
YD h ev ->
exists next,caller_path YiY(YBE second)u(Y6g second)next /\
caller_path YalY(Y6g second)next(creation_body second)h /\
reached(creation_body second)h(Y6g second)next /\YD next ev /\
spendable next ev+12000<=spendable h ev.
Proof.
intros M Fr P Pre;destruct(YkfG second)as(First & Different & Marked & Shape).
assert(Cut:prefix_target(fun p=>YiY p ||YalY p) [] (creation_body second)=Some(Y6g second))
by(destruct second;reflexivity).
destruct(YSF _ _ _ _ _ _ _ P Cut ltac:(destruct second;reflexivity))as(site & ToTail & Tail).
destruct(YdlN YalY Ycea _ _ _ _ ToTail)as[L|(nd & x & _ & To & Rest)].
{ pose proof(YboG _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(YboG _ _ _ _ _ To)as F;rewrite First in F;injection F as <-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
assert(Check:prefix_gas(fun p=>YalY p ||Ycea p)YgGq(creation_body second)=true)
by(destruct second;vm_compute;reflexivity).
pose proof(YdMW(Yau7 ev)(Ydp9 ev)(Ydqb ev)_ _ _
(Ykfx(before_price second)h ev M Fr)_ _ _ _ _ To Check(reached_root _ h))as Seen.
change(Yau7 ev h x)in Seen;destruct(Seen Pre)as(Act & C).
rewrite Shape in Rest,R.
destruct(YijS true _ x site ev second _ Mx Fr Act Rest)as(next & More & Visit & E & Debit).
assert(Here:caller_path(YbVK true)(Y6g second)next(Y6g second)next)
by(apply at_mark;destruct second;reflexivity).
pose proof(YY8 _ _ _ _ _ _ More Here)as Eq;subst site.
exists next;refine(conj Tail(conj ToTail(conj(Yn _ _ _ _ _ _ R Visit)(conj E _)))).
exact(N.le_trans _ _ _ Debit C).
Qed.
End Qa5I.

Module QdxN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbJ9 QaPZ QhC QaeS QJ3 QWp QarQ QeD Qa9H Qvg QbYw Qas QY QT QU Qke Qeq Qgw QpG Qb8 Qan QZ Qap QaD Qhk Qa6 QgR Qai QJ Qac Qaa QmP QN QG Qbh QgS Qa7.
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

Theorem YigC input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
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
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
YdV pre post ev rec /\Yj post ev 32=Yj pre ev 32 /\
spendable post ev=spendable pre ev.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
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
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ destruct Mode as[Mode|Mode].
- assert(KeyArg:YdQ g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(Yewn input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Key:Yb4 g bs tx msg fence first target).
{ refine(Yb2 en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yiz en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Ypy;[exact Fr|cbn in I;lia|lia]. }
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_ & Lz & High).
exact High. }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->
memory post q=memory pre q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Frame))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q(See & _);apply Watch.
+ destruct See as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia.
+ intros i I;apply YSA;[exact(Y8i ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj pre ev i).
{ intros i I;apply Watch;[rewrite Yq by lia;lia|].
intros j J Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybh;rewrite !W by auto;reflexivity].
Qed.
End Loss.
End QdxN.

Module QdxO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import asm.
Import QaKI QPY QRK QY QU QaJ QaF Qak QaE QBF QQ Qid Qbp QJ Qac QN Qbh QgS Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.


Definition Ydpa:=Op asm.Sub[Var Local(strlit "gl");panLang.Shift ast.Lsr(Var Local(strlit "gl"))(panLang.Const(n2w 6))]:exp 64.
Definition Ydo7:=panLang.Store(Yfl(strlit "ev")64)
(Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")]).
Definition YcjM:=Dec(strlit "gl")One(Ya7(strlit "ev")64)
(Dec(strlit "create_gas")One Ydpa(Seq Ydo7 YFg)).



Theorem Yic9(s t:S)ev r:
mapped s ->YD s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(YcjM,s)=(r,t) ->
exists u last gas,reached YcjM s YFg u /\gas_step s u ev /\YXG s u /\
Ya u(strlit "create_gas")gas /\spendable u ev+w2n gas=spendable s ev /\
evaluate(YFg,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Act F E.
unfold YcjM in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Ya7(strlit "ev")64))as[v|]eqn:A in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
destruct(YPI _ _ _ A)as([gl] & ->).
pose proof(Ym5 _ _ _ _(Ydy s _ ev 64 Act)A)as Reg.
set(x:=set_var(strlit "gl")(ValWord gl)s).
set(gas:=(gl-word_lsr gl 6)%w).
assert(G:Ya x(strlit "gl")gl)by(unfold x,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(B:eval x Ydpa=Some(ValWord gas)).
{ unfold Ydpa;cbn[eval extra.OPT_MMAP];rewrite !G;reflexivity. }
destruct(bool_decide _)in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
lazymatch type of E with context[evaluate(Dec _ _ _ _,?st)]=>change st with x in E end.
destruct(evaluate(Dec(strlit "create_gas")One Ydpa(Seq Ydo7 YFg),x))as[o z]eqn:D in E;injection E as -> <-.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;rewrite B in D.
set(y:=set_var(strlit "create_gas")(ValWord gas)x).
destruct(bool_decide _)in D;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate D].
lazymatch type of D with context[evaluate(Seq _ _,?st)]=>change st with y in D end.
destruct(evaluate(Seq Ydo7 YFg,y))as[o last]eqn:R in D;injection D as -> <-.
destruct(seq_split _ _ _ _ _ R)as[(u & Store & Run)|(Ne & Store)].
2:{
unfold Ydo7 in Store;rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
destruct(eval y _)as[[[ptr]| |]|]in Store;try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store).
destruct(eval y _)in Store;try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store).
destruct(mem_stores _ _ _ _)in Store;[injection Store as Eq _;congruence|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Store]. }
exists u,last,gas.
assert(Y:Ya y(strlit "create_gas")gas)by(unfold y,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(X:Ya y(strlit "gl")gl)by(unfold y,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact G]).
split.
- unfold YcjM;refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Store)).
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact A|repeat constructor]]|eapply dec_run;[exact B|repeat constructor]].
- split;[exact(gas_store y u ev(Yfl(strlit "ev")64) (Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")])eq_refl Act Store)|].
split.
+ intros name I;rewrite(proj1(Ybi _ _ _ _ Store)).
unfold y,x,set_var;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
+ split;[unfold Ya;rewrite(proj1(Ybi _ _ _ _ Store));exact Y|].
split;[|exact(conj Run eq_refl)].
assert(V:eval y(Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")])=Some(ValWord(gl-gas)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite X,Y;reflexivity. }
destruct(YbE _ _ _ _ _ _(Ydy y _ ev 64 Act)V Store)as(_ & Balance & Keep).
unfold spendable,Ybh,Yj;rewrite Balance,Reg,Keep by(intro Bad;apply Ydg in Bad;change(dimword 64)with 18446744073709551616 in *;lia).
assert(L:w2n gas<=w2n gl).
{ unfold gas;rewrite word_sub_w2n;[lia|apply WORD_LS;rewrite w2n_lsr;change(w2n gl/64<=w2n gl);apply N.div_le_upper_bound;lia]. }
rewrite word_sub_w2n by(now apply WORD_LS);unfold y,x;cbn[set_var set_locals memory];lia.
Qed.
End QdxO.

Module Qbgs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaKI QPY QUL QT Qke QaJ QbV QaE Qa0 QBF QTs QQ Qbp Qab QJ Qac QN Qam.
Import QRK QdxO Qa69 Qap QgS.
Import QU Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Import extra.


Import ListNotations.


Definition creation_fee ev(p:prog 64):=forall(s t:S)r,mapped s ->YG ev ->YD s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(p,s)=(r,t) ->spendable t ev<=spendable s ev.

Lemma creation_charge ev args:creation_fee ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Fr Act F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
destruct(clock s=?0)eqn:Tick in E;[(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "charge_state_gas")args b ls rt).
{ exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(YcbG s z ev _ args b ls rt o M Fr Act(or_intror eq_refl)Entry Body)as Bound.
destruct o as[[| | | |v|tag ex|evt]|];try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)|];injection E as _ <-;exact(Bound Logic.I).
- injection E as <- <-;apply Bound.
destruct F as[Bad|[(z0 & Bad)|(ex0 & Eq)]];[discriminate Bad|discriminate Bad|injection Eq as -> _;reflexivity].
Qed.

Lemma YfJv ev k e:creation_fee ev(Assign Local k e).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E)end.
injection E as <- <-;reflexivity.
Qed.

Lemma Yigq ev c k e args:
creation_fee ev(If c(Seq(Assign Local k e)(panLang.Call(Some(None,None))(strlit "charge_state_gas")args))panLang.Skip).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try(destruct F as[->|[(v0 & ->)|(v0 & ->)]];discriminate E).
destruct(negb _)in E.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;reflexivity. }
destruct(seq_split _ _ _ _ _ E)as[(u & A & B)|(N & A)].
- assert(Au:YD u ev).
{ rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(eval s e)in A;[|discriminate A].
repeat match type of A with context[if ?b then _ else _]=>destruct b eqn:? in A;try discriminate A end.
injection A as <-;exact Act. }
exact(N.le_trans _ _ _(creation_charge ev args u t r(YP _ _ _ _ A M)Fr Au F B)
(YfJv ev k e s u None M Fr Act(or_introl eq_refl)A)).
- exact(YfJv ev k e s t r M Fr Act F A).
Qed.

Definition creation_charge_site:=match YRv with
| Dec _ _ _(Seq q _) =>q | _=>panLang.Skip end.

Lemma YifS ev:
Yam3 ev creation_charge_site /\creation_fee ev creation_charge_site.
Proof.
split.
- apply gas_if,Ydxn;[apply Ydxk;unfold Yam2;intros[H|H];discriminate H|apply Ydxl].
- apply Yigq.
Qed.

Theorem Yek1(s t:S)ev r:
mapped s ->YG ev ->YD s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(YRv,s)=(r,t) ->
(gas_step s t ev /\spendable t ev<=spendable s ev) \/
exists u last gas,reached YRv s YFg u /\gas_step s u ev /\YXG s u /\
Ya u(strlit "create_gas")gas /\spendable u ev+w2n gas<=spendable s ev /\
evaluate(YFg,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Act F E.
change(evaluate(Dec(strlit "new_account_charged")One(panLang.Const(n2w 0))
(Seq creation_charge_site YcjM),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)in E;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate E].
set(x:=set_var(strlit "new_account_charged")(ValWord(n2w 0))s).
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>change st with x in E end.
destruct(evaluate(Seq creation_charge_site YcjM,x))as[o z]eqn:R in E;injection E as -> <-.
destruct(YifS ev)as[Steps Debit].
destruct(seq_split _ _ _ _ _ R)as[(y & A & B)|(N & A)].
- destruct(Steps x y None M Act(or_introl eq_refl)A)as(Move & Loc).
pose proof(Debit x y None M Fr Act(or_introl eq_refl)A)as Bound.
assert(Ay:YD y ev)by(unfold YD;rewrite(proj1 Move);exact Act).
destruct(Yic9 y z ev r(YP _ _ _ _ A M)Ay F B)
as(u & last & gas & Visit & Tail & Names & Arg & Credit & Run & End).
right;exists u,last,gas.
split.
+ refine(Yn _ _ _ _ _ _ _ Visit).
refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ A)).
eapply reached_child;[apply reached_root|eapply dec_run;reflexivity].
+ split;[exact(YcnQ x y u ev Move Tail)|].
split.
* intros k H;rewrite(Names k H),(Loc eq_refl k H);destruct H as[->| ->];reflexivity.
* refine(conj Arg(conj _(conj Run End)));rewrite Credit;exact Bound.
- left;exact(conj(proj1(Steps x z r M Act(or_intror F)A))(Debit x z r M Fr Act(or_intror F)A)).
Qed.
End Qbgs.

Module QcIX.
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
Import QbDf QPY QZi QRK QaXW QWp QKJ Qas QY QU QZ Qap QWz QaD QQ Qab QJ Qac Qaa QaR QN Qa7.
Import Qbgs QgS Qbh.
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




 
Definition creation_frame(post u:S)ev(rec:word 64):Prop:=
forall q,w2n rec<=w2n q ->(forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w) ->
memory u q=memory post q.

Theorem YifL post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(Live ev rec(ev+n2w 112)%w last /\creation_frame post last ev rec /\spendable last ev<=spendable post ev) \/
exists u stop gas,
reached after_sender post YFg u /\Ya u(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w u /\creation_frame post u ev rec /\
(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
Ya u(strlit "create_gas")gas /\spendable u ev+w2n gas<=spendable post ev /\
evaluate(YFg,u)=(o,stop) /\Yl last=Yl stop.
Proof.
intros M Fr Gap Before After F(v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Same:spendable v ev=spendable post ev).
{ destruct Fr as(_ & End & _);change(w2n ev+280<=2965299200)in End.
unfold spendable,Ybh,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(Yek1 v final ev o(path_mapped _ _ _ _ M At)Fr(proj1(proj1 St))F Run)
as[(Step & Bound)|(u & stop & gas & Site & Move & Loc & Arg & Bound & Tail & End)].
- left.
assert(StepLast:gas_step v last ev)by(change(gas_step v(Yl last)ev);rewrite Exit;exact Step).
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v last Fr Gap Before After StepLast L)as(Next & Keep & _).
split;[exact Next|split].
+ intros q H Away;rewrite Keep by assumption;exact(High q H).
+ change(spendable(Yl last)ev<=spendable post ev);rewrite Exit,<-Same;exact Bound.
- right;exists u,stop,gas.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & Keep & Hold).
rewrite Same in Bound.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj _(conj Arg(conj Bound(conj Tail(eq_trans Exit End))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ intros q H Away;rewrite Keep by assumption;exact(High q H).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QcIX.

Module QdxP.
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
Import QDj QZi QaV9 QcIX Qa07 QbX3 QbX2 QRK QaeS QWp QarQ QbX4 Qvg Qbdv Qas QY QT QU Qke Qb8 Qan QZ Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qbh QgS Qa7.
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

Theorem Yif2 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
forall w fin gas,
reached after_sender post YFg w ->Ya w(strlit "contract_address")ca ->
Live ev rec(ev+n2w 112)%w w ->creation_frame post w ev rec ->
(exists owns,YZ w bs tx msg fence first owns /\owns ca 24) ->
Ya w(strlit "create_gas")gas ->spendable w ev+w2n gas<=spendable post ev ->
evaluate(YFg,w)=(o,fin) ->Yl last=Yl fin ->
exists v final,reached after_sender post gc_t2 v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\creation_frame post v ev rec /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
Ya v(strlit "create_gas")gas /\spendable v ev+w2n gas<=spendable post ev /\
evaluate(gc_t2,v)=(o,final) /\Yl last=Yl final.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas At Key L Rec(owns & R & Own)ArgGas Budget Run Exit.
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YenF input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & FirstKeep & Rest & Done).
destruct Held as(group & Group & Field).
assert(Path:reached after_sender post deploy_checks x)by
exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first group).
set(Ok:=fun u:S=>C u /\Hold u /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I & H & Keep).
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj Lx(conj Group(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)KeyX Rest)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & RootRead & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ group(conj Rm Field))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res group Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La & Ra & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Root))U P Time Floor Before After Fr Gap Cls Layout La RootRead)
as(Held & Hb & Lb).
exact(Move b exit Eb(conj Lb(conj(Held group Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit v Done Result)as(Lv & Rv & HighV).
assert(High:forall q,w2n rec<=w2n q ->memory v q=memory w q)by
exact(fun q Q=>eq_trans(HighV q Q)(FirstKeep q Q)).
exists v,final.
refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj Lv(conj _(conj(ex_intro _ group(conj Rv Field))(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- intros q Q Away;rewrite High by exact Q;exact(Rec q Q Away).
- unfold Ya,v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact ArgGas.
- destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
unfold spendable,Ybh,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
Qed.
End Loss.
End QdxP.

Module Qbgt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QaUD QapL QaXW QFO QbSR QcuN Qba3 QcIS QY Qqs Qb8 Qap QaF QbV Qak Qaim QQ QeV Qqk QN Qbh QgS Qajf Qa7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example collision_shape:nonce_tail true=
Seq(Yt5 184 "create_gas")(Seq Yo2 YHU).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YeiO(s t:S)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->Yj t ev 32=Yj s ev 32 /\spendable t ev<=spendable s ev.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yt5 184 "create_gas",s)=(None,u) /\
evaluate(Yo2,u)=(None,v) /\evaluate(YHU,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(YaB(Yt5 184 "create_gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB Yo2 _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(YEM(Yt5 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM _ _ u t ex(proj1(YP _ _ _ _ A M))credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(YP _ _ _ _ A M)as Mu.
pose proof(YdnP s u ev rec Fr Gap St A)as X.
pose proof(Ycyq ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
pose proof(YP _ _ _ _ B Mu)as Mv.
assert(Keep:forall i,i<>184 ->i<=192 ->Yj u ev i=Yj s ev i).
{ intros i Ne Small.
pose proof(proj1(proj1 St))as Ev.
pose proof A as E;unfold Yt5 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:Addr;try discriminate E.
destruct(eval s(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")]))as[w|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:Write in E;try discriminate E.
destruct(Yzq[184] (Yfl(strlit "ev")184)
(Op asm.Add[Ya7(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr w eq_refl Ev Addr V)
as(j & scalar & [<-|[]] & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ Addr V A))).
intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
split.
- refine(eq_trans(YaJj YHU v t ev rec 2 r reject_push_effect Mv Fr Gap(proj1(proj1 Y))C _)_).
+ destruct Flow as[(val & ->)|(ex & ->)];[exact Logic.I|reflexivity].
+ rewrite(YdIN u v ev Mu Fr(proj1(proj1(proj1(proj1 X))))B);apply Keep;lia.
- assert(Push:spendable t ev=spendable v ev).
{ destruct Flow as[(val & ->)|(ex & ->)].
- exact(YeZi v t ev rec val Mv Fr(proj1(proj1(proj1 Y)))C).
- exact(YeZj v t ev rec ex Mv Fr(proj1(proj1(proj1 Y)))C). }
rewrite Push.
refine(N.le_trans _ _ _(YcL1 u v ev Mu Fr(proj1(proj1(proj1(proj1 X))))B)_).
unfold spendable,Ybh;rewrite !Keep by lia;reflexivity.
Qed.
End Qbgt.

Module Qbgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QRK QFO QY Qke QaJ QaF Qak QaE QBF QQ Qbp QJ Qac QN Qbh QgS Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.
Lemma YeLz(s t:S)ev r:
mapped s ->YD s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(gc_t2,s)=(r,t) ->
exists hit u last,reached gc_t2 s(YLu hit)u /\gas_step s u ev /\YXG s u /\
FLOOKUP(locals u)(strlit "create_gas")=FLOOKUP(locals s)(strlit "create_gas") /\
spendable u ev=spendable s ev /\
evaluate(YLu hit,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M A F E.
destruct(Ygsk _ _ _ F E)as[(Site & Done)|(Site & Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj eq_refl(conj eq_refl(conj Done eq_refl))))));repeat split;intros;reflexivity. }
set(slot:=match YcN with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcN with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YLu false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0 & ->)|(v0 & ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YLu false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YLu false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Yam3 ev store)by(apply Ybr5;vm_compute;reflexivity).
assert(L:YXG s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u & Write & Tail)|(Bad & Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step & Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj _(conj _(conj Tail eq_refl)))))).
+ intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
+ change(evaluate(panLang.Store(Yfl(strlit "ev")72)(panLang.Const(n2w 0)),x)=(None,u))in Write.
rewrite(proj1(Ybi _ _ _ _ Write));unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(YbE _ _ _ _ _ _(Ydy x _ ev 72 A)
(eq_refl:eval x(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))Write)as(_ & _ & Keep).
unfold spendable,Ybh,Yj;rewrite !Keep by(intro Bad;apply Ydg in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity.
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0 & ->)|(v0 & ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0 & ->)|(v0 & ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End Qbgu.

Module Qba4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QGw QIQ QbrA QPY QZi QcIX Qbgu QE0 QFO QWp QbKf QeD Qb9 Qvg Qas QY QT QU Qke Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG Qbh QgS.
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

Definition Ygr9(post last:S)ev rec ca o gas:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\Ycv bs tx msg fence first en addr /\
Live ev rec(ev+n2w 112)%w en /\
creation_frame post en ev rec /\
Ya after(strlit "create_gas")gas /\spendable en ev+w2n gas<=spendable post ev /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrm(x z last:S)ls rt val addr ev rec ca o gas:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists p final,reached after_sender post gc_t2 p /\Ya p(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w p /\creation_frame post p ev rec /\
(exists owns,YZ p bs tx msg fence first owns /\owns ca 24) /\
Ya p(strlit "create_gas")gas /\spendable p ev+w2n gas<=spendable post ev /\
evaluate(gc_t2,p)=(o,final) /\Yl last=Yl final) ->
Ygr9 post last ev rec ca o gas.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & final & At & CA & L & Frame & (owns & R & Own) & Gas & Budget & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(YeLz p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & GLoc & Paid & Arm & Exit).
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
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Yk7 bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj _(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros q Q Away;exact(eq_trans(proj2(proj2(proj2 G))q Away)(Frame q Q Away)).
- unfold Ya;rewrite Names,GLoc;exact Gas.
- change(spendable(Yl en)ev+w2n gas<=spendable post ev);rewrite Init;change(spendable u ev+w2n gas<=spendable post ev);now rewrite Paid.
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
Definition Yb4p(post last:S)ev rec ca o gas(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u /\creation_frame post u ev rec /\
Ya after(strlit "create_gas")gas /\spendable after ev+w2n gas<=spendable post ev /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrn input ctxt s0 k sys lower kb ev rec(post last d:S)ca o gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Ygr9 post last ev rec ca o gas ->
exists hit,Yb4p post last ev rec ca o gas hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Frame & Gas & Budget & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(YeWQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros q Q Away;exact(eq_trans(Hi q Q)(Frame q Q Away)).
- split;[exact Gas|split].
+ assert(W:forall q,w2n rec<=w2n q ->memory after q=memory en q).
{ destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Q;rewrite(f_equal memory E:memory after=memory t).
exact(eq_trans(High q ltac:(lia))(Hi q Q)). }
destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
unfold spendable,Ybh,Yj;rewrite !W by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qba4.

Module Qa3a.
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
Import QaUD QbDf QZi QcIX QdxP Qbgt Qba4 QWp QeD Qvg Qas QY QT QU Qeq Qgw QpG Qjf Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG QgS Qa7.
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

Definition YNT(post last:S)ev rec:Prop:=
Ydo post last ev rec /\Yj last ev 32=Yj post ev 32 /\
spendable last ev<=spendable post ev.

Lemma Yek3(post u:S)ev rec:
YG ev ->w2n rec+104<=w2n ev ->creation_frame post u ev rec ->
YdV post u ev rec /\Yj u ev 32=Yj post ev 32.
Proof.
intros(_ & Roof & _)Gap Keep.
assert(Top:w2n ev+280<=dimword 64)by(change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q(Watch & _);apply Keep.
+ destruct Watch as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia.
+ intros i I;apply YSA;[exact(Y8i ev rec q Gap Watch)|exact Top|cbn in I;lia].
- apply Keep;[rewrite Yq by lia;lia|].
intros i I Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia.
Qed.

Theorem Yif4 post last ev rec ca o gas:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yb4p s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas true ->
YNT post last ev rec.
Proof.
intros M Fr Gap Flow(u & after & stop & addr & _ & Keep & _ & Bound & _ & _ & St & Hi & _ & _ & _ & _ & Next & Run & End).
pose proof(path_mapped _ _ _ _ M Next)as Ma.
destruct(YeiO after stop ev rec o Ma Fr Gap St Flow Run)as(Len & Debit).
pose proof(proj1(Ya24 after stop ev rec o Ma Fr Gap St Flow Run))as Bank.
destruct(Yek3 post after ev rec Fr Gap(fun q Q Away=>eq_trans(Hi q Q)(Keep q Q Away)))as(Obs & Size).
change(YNT post(Yl last)ev rec);rewrite End.
split.
- split;[exact(proj1 Bank)|intros q W;exact(eq_trans(proj2 Bank q W)(Obs q W))].
- split;[exact(eq_trans Len Size)|change(spendable stop ev<=spendable post ev);lia].
Qed.

Theorem Yifo input ctxt s0 k sys lower kb ev rec(x z last d:S)ca o ls rt val addr:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
YNT post last ev rec \/
exists gas,Yb4p s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false.
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive.
destruct(YifL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap Before After Flow Alive)as[(L & Keep & Bound)|(w & fin & gas & Site & CA & LiveW & Frame & Own & Arg & Bound & Run & End)].
- left;destruct(Yek3 post last ev rec Fr Gap Keep)as(Obs & Size).
exact(conj(conj(proj1(proj2(proj1(proj1 L))))Obs)(conj Size Bound)).
- pose proof(Yif2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Dispatch Body)U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas Site CA LiveW Frame Own Arg Bound Run End)as Account.
pose proof(Ykrm s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls rt val addr ev rec ca o gas
C Ent A Key M Fr Gap Before After Flow Account)as Entry.
destruct(Ykrn s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec post last d ca o gas
D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Entry)as[[]Case].
+ left;exact(Yif4 post last ev rec ca o gas M Fr Gap Flow Case).
+ right;exists gas;exact Case.
Qed.
End Loss.
End Qa3a.

Module QdxQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC Qbch QciX QzY QVd QbeF QEr Qa9I Qa8s QaRb Qb9 QaJT Qvg QeH Qas QY QT QU Qan QaK QFC QGB QaD QQ Qa6 Qab Qai QJ QaW Qac Qaa QN Qaq QdY QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

 
Theorem YigJ input ctxt s0 k d kb(entry result:S)m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped entry ->Tables entry ->Key entry ca ->
Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->
Yj entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
Yp7 o ->evaluate(Yh guestFn_start_child,entry)=(o,result) ->
exists z last,Yl result=Yl last /\Y5d entry z /\YXl entry z /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z /\Key z ca /\Yb1 entry z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory entry a) /\
reached(Yh guestFn_start_child)entry YRI z /\evaluate(YRI,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(YaNj entry result m ca o(proj1 M)Cm Kind Cell Flow EntryRun)
as(z & last & Loc & (a & b & c & mid & e & f & A & (Del & _ & rv & Done) & B &
(MarkSite & AddrC & markval & Mark) & E & (VisitE & Arg & ret & Run) & F) & Guard & Tail & Exit).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta & Ka).
destruct(YbpY input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site(Yn _ _ _ _ _ _ Route Del)Eq Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)
as(Tb & Kb & Step & HighB & MsgB).
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc0).
pose proof(path_mapped _ _ _ _ M MarkSite)as Mc.
destruct(YQZ c mid bs pl rows n bo arr tx log builder msg fence first ca markval Mc Tc AddrC Kc0 Mark)
as(Tv & KeepV & HiV & WordsV).
pose proof(Yb2 c mid bs tx msg fence first ca KeepV Kc0)as Kv.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first mid e ca E Tv Kv)as(Te & Ke).
pose proof(Yn _ _ _ _ _ _ Route VisitE)as At.
pose proof(path_mapped _ _ _ _ M VisitE)as Me.
assert(Keys:YXl entry e).
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals mid),
(Y93 c mid guestFn_mark_account_created markval(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem),
(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals entry).
exact(Y93 a b guestFn_destroy_storage rv(proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl)Done k0 Mem). }
assert(Pass:Yb1 entry e bs tx msg fence first).
{ intros X H;exact(Ya1 mid e _ _ _ _ _ E X(KeepV X
(Ya1 b c _ _ _ _ _ B X(proj1(proj2 Step X(Ya1 entry a _ _ _ _ _ A X H)))))). }
assert(High:forall q,scratchStart<=w2n q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),HiV,(f_equal memory B:memory c=memory b),HighB,(f_equal memory A:memory a=memory entry);auto. }
assert(Msg:forall q,YA msg 176 q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),WordsV,(f_equal memory B:memory c=memory b),MsgB,(f_equal memory A:memory a=memory entry);auto. }
pose proof(YaN _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(Ydpv input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))
as(en & fin & v & Visit & Addr & (R & Ix & Order & Links) & Kc & Own & Message & Scratch & Body & End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof R as(heap & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BlockKey & _).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base & BG & K).
rewrite BlockKey in BG;injection BG as <-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite <-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Ya3n en fin bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)
as(New & Idx & Fields & All & Keep & Hi & Words).
pose proof(eq_trans F End)as Final.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first fin z ca Final
(conj New(conj Idx(conj Fields All))) (Yb2 en fin _ _ _ _ _ _ Keep Kc))as(Tz & Kz).
exists z,last;split;[exact Exit|split;[exact Loc|]].
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys;[exact Ptr|cbn[frame_keys List.map List.In];auto 8]).
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Y93 en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above);exact(High q Low). }
refine(conj Tz(conj Kz(conj _(conj _(conj Guard Tail))))).
- intros X H;exact(Ya1 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros q In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption || reflexivity.
Qed.
End Entry.
End QdxQ.

Module QbeN.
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
Import Q8a Qbw4 QEr QWL QFO QtN QkI Qqi QY QT QU QQ Qat Qbp Qab QJ Qac Qaa QN QnL.
Open Scope N_scope.

Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Theorem Yek5(s t:S)sp fp ca sender r gas:
mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->
Ya s(strlit "create_gas")gas ->Yp7 r ->evaluate(nonce_tail false,s)=(r,t) ->
exists x z,reached(nonce_tail false)s Y22 x /\Yl x=Yl s /\
Ya x(strlit "contract_address")ca /\Ya x(strlit "sender_address")sender /\
Ya x(strlit "child_mark")sp /\Ya x(strlit "child_mem_mark")fp /\
Ya x(strlit "create_gas")gas /\evaluate(Y22,x)=(r,z) /\Yl t=Yl z.
Proof.
intros M Sp Fp Ca Sender Gas Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(YdFP s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)
as(a & u & last & At & Read & -> & Body & End).
rewrite Sp in Read;injection Read as <-.
destruct(YdFP _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)
as(b & x & z & Next & Get & -> & Tail & Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as <-.
eexists;exists z;split;[exact(Yn _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Lemma YifB {F}(s:state 64 F)vs ls rt gas:
Ya s(strlit "create_gas")gas ->
extra.OPT_MMAP(eval s)YaAt=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[YaAt extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem Yelk(x z:S)ev sp fp ca sender r forwarded:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->
Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->
Ya x(strlit "create_gas")forwarded ->Yp7 r ->evaluate(Y22,x)=(r,z) ->
exists m site last bank,reached Y22 x YTa site /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals site=globals x |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj x ev 168 /\Yj site m 160=Yj x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
Yj site m 40=panSem.Word forwarded /\Yj site m 48=panSem.Word bank /\
evaluate(YTa,site)=(r,last) /\Yl z=Yl last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Arg Flow Run.
destruct(Yb7s x z _ _(strlit "child_message")YaAt YTa r(proj1 M)
ltac:(vm_compute;reflexivity)Flow Run)as(b & ls & rt & t & val & last & Entry & Body & Shape & Ty & Tail & End).
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(YIp(dec_clock x)vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(Ydpy x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YaTX en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
pose proof(YifB x vs ls rt forwarded Arg Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
fold en in Input;unfold Ya in Input,Value;rewrite Input in Value;injection Value as <-.
destruct(Ycja en t fp sp forwarded bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(m' & [= <-] & Debit & Bank).
destruct(YcL3 en t fp sp forwarded bank sender ca(ValWord m)
(proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(YOX en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(YUk en t fp sp forwarded bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last,bank.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Debit(conj Bank(conj Tail End)))))))))))).
intros a H;apply Outside;unfold YwE;lia.
Qed.
End QbeN.

Module QdxR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi Qa3a QEr QbeN Qba4 QFO QWp QeD Qas QY QU Qgw Qb8 QZ Qap QQ Qab QJ Qac Qaa QaR QN QkW QdY Qbh QgS.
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

Theorem YigY post last ev rec ca o gas:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yp7 o ->
Yb4p s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
exists a site final m sp fp sender bank,
reached after_sender post(nonce_tail false)a /\
reached(nonce_tail false)a YTa site /\evaluate(YTa,site)=(o,final) /\
Yl last=Yl final /\Yaw a ev rec /\
Ybu a bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first a sender /\
(exists owns,YZ a bs tx msg fence first owns /\owns ca 24) /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj a ev 168 /\Yj site m 160=Yj a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
Yj site m 40=panSem.Word gas /\Yj site m 48=panSem.Word bank /\
YdV post site ev rec /\Yj site ev 32=Yj post ev 32 /\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow(u & a & stop & sender & _ & Keep & Arg & Bound & Held & Tables & Stack & Hi & _ & Ca & Sender & Key & Path & Run & Result).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(YeK a ev rec Stack)as(ptr & Ptr & _ & Cap).
rewrite Sp in Ptr;injection Ptr as <-.
destruct(Yek5 a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Gx & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yelk x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Gx Flow Body)as(m & site & final & bank & Visit & Cm & Cs & Ms & Fs & _ & Fits & Room & Gl & From & To & A & B & Outside & Gas & Bank & Tail & Exit).
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,site,final,m,sp,fp,sender,bank.
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ At Visit)|split;[exact Tail|]]].
split;[exact(eq_trans Result(eq_trans End Exit))|].
refine(conj Stack(conj Tables(conj Key(conj Held(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Fits(conj Room(conj Cap(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Gas(conj Bank _))).
destruct(Yek3 post site ev rec Fr Gap
(fun q Q Away=>eq_trans(Outside q(or_intror(N.le_trans _ _ _ Cap Q)))(eq_trans(Hi q Q)(Keep q Q Away))))as(Obs & Size).
split;[exact Obs|split;[exact Size|]].
unfold spendable,Ybh,Yj;rewrite !Outside by(right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Bound.
Qed.
End Loss.
End QdxR.

Module QdxS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi Qa3a QEr QbeN Qba4 QFO QWp QeD Qas QY QU Qgw Qb8 QZ Qap QQ Qab QJ Qac Qaa QaR QN QkW QdY Qbh QgS.
Import QdxR QaHA QT QxT Qgg.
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

Theorem Yii9 post last ev rec ca o gas:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yp7 o ->
Yb4p s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
exists a site final m sp fp sender bank r,
reached after_sender post(nonce_tail false)a /\
reached(nonce_tail false)a(Yh guestFn_start_child)site /\
evaluate(Yh guestFn_start_child,site)=(r,final) /\
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
Ya site(strlit "kind")(n2w 2) /\YiE site Yfw /\
Ya site(strlit "out_start")(n2w 0) /\Ya site(strlit "out_size")(n2w 0) /\
Yl last=Yl final /\Yaw a ev rec /\
Ybu a bs pl rows n bo arr tx log builder msg fence first /\
Ycv bs tx msg fence first a sender /\
(exists owns,YZ a bs tx msg fence first owns /\owns ca 24) /\
Ya site(strlit "cm")m /\Ya site(strlit "contract_address")ca /\
Ya site(strlit "child_mark")sp /\Ya site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
globals site=globals a |+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender /\Yj site m 32=panSem.Word ca /\
Yj site m 152=Yj a ev 168 /\Yj site m 160=Yj a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
Yj site m 40=panSem.Word gas /\Yj site m 48=panSem.Word bank /\
YdV post site ev rec /\Yj site ev 32=Yj post ev 32 /\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow Nonce.
destruct(YigY s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)
as(a & caller & stop & m & sp & fp & sender & bank & Path & Next & Run & Exit & St & Tables & Key & Held &
Cm & Ca & Ms & Fs & Low & Fits & Room & Cap & G & From & To & A & B & Outside & Gas & Bank & Obs & Len & Budget).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Mc.
destruct(YbE2 caller stop m sp fp ca o(proj1 Mc)Cm Ms Fs Ca Flow Run)
as(site & final & r & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Body & End & Result).
exists a,site,final,m,sp,fp,sender,bank,r.
refine(conj Path(conj(Yn _ _ _ _ _ _ Next At)(conj Body(conj Result(conj Kind(conj Scalar(conj Start(conj Size _)))))))).
refine(conj(eq_trans Exit End)(conj St(conj Tables(conj Key(conj Held _))))).
refine(conj Msg(conj Contract(conj Mark(conj Mem(conj Low(conj Fits(conj Room(conj Cap _)))))))).
rewrite(f_equal globals Eq:globals site=globals caller).
unfold YdV,spendable,Ybh,Yj;rewrite(f_equal memory Eq:memory site=memory caller).
exact(conj G(conj From(conj To(conj A(conj B(conj Outside(conj Gas(conj Bank(conj Obs(conj Len Budget)))))))))).
Qed.
End Loss.
End QdxS.

Module Qbgv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi QhC QaVn QdxQ QEr Qba4 QdxS QSX QE0 QavU QeD Qvg Qas QY Qgg QU Qgw Qan Qga QaK QZ QbF Qap Qbg QFC QaE QaD QQ Qa6 Qab Qai QBe QJ Qac Qaa QmP QN QdY QG Qbh QgS Qbl.
Import Qb9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Theorem Yigd input ctxt s0 k d kb post last ev rec ca o gas lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Ydp post ev ->
aligned 3 ca ->w2n msg+176<=w2n ca ->Yp7 o ->
Yb4p s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH post last ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached Yz d YfJ z /\evaluate(YfJ,z)=(Some(panSem.Return rv),final) /\
Yl last=Yl final /\Tables z /\Key z ca /\
Ya z(strlit "cm")m /\Ya z(strlit "kind")(n2w 2) /\
YiE z(strlit "csnap"::Yfw) /\
Ya z(strlit "child_mark")sp /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca /\Yj z m 32=panSem.Word ca /\
Yj z m 16=panSem.Word sender /\Ycv bs tx msg fence first z sender /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=w2n rec /\
Yj z m 40=panSem.Word gas /\Yj z m 48=panSem.Word bank /\
YD z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ybd z /\YdV post z ev rec /\Ydp z ev /\
spendable z ev+w2n gas<=spendable post ev.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce.
destruct(Yii9 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)
as(a & entry & result & m & sp & fp & sender & bank & r & Path & Next & Run & Outcome & Kind & Scalars & Start & Size & Back &
St & T & KeyA & Held & Cm & Ca & Ms & Fs & Low & Fits & Room & Cap & Gl & From & To & A & B & Outside & Gas & Bank & Obs & Length & Budget).
pose proof(Yn _ _ _ _ _ _ Path Next)as At.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(YafB a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Yb1 a entry bs tx msg fence first).
{ intros owns R.
refine(Yiz a entry bs tx msg fence first owns R(YbN _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Yb2 a entry bs tx msg fence first ca Pass(conj Al(conj CaLow Held)))as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:Yp7 r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
pose proof(Yn _ _ _ _ _ _ Route At)as Dispatch.
destruct(YigJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb entry result m ca r lower
D Site Dispatch U P Time Floor Eq Layout SK Before After Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yj z ev i=Yj entry ev i)by(intros;apply High;rewrite Yq by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:YD z ev)by(unfold YD;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:Ybd z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:YdV post z ev rec).
{ intros q I;rewrite High;[exact(Obs q I)|].
destruct I as([(i & Small & ->)|Big] & _);[rewrite Yq by lia|];lia. }
assert(Le:Ydp z ev)by(exact(Yrs post z ev Len(eq_trans(Fields 32 ltac:(lia))Length))).
assert(Paid:spendable z ev+w2n gas<=spendable post ev)by(unfold spendable,Ybh;rewrite !Fields by lia;exact Budget).
destruct(YaAu entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(YqH post(Yl last)ev rec);rewrite Back,Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _)Paid)))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(Yn _ _ _ _ _ _ Dispatch(Yn _ _ _ _ _ _ Guard Open))(conj Body(conj(eq_trans Back Exit)(conj Tz(conj Kz _)))))).
destruct Loc as(Snap & Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0 & H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[Yfw List.map List.In];auto 8);exact Ca|].
split;[unfold Yj;rewrite High;[exact To|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact From|rewrite Yq by lia;lia]|].
split.
{ refine(YgF entry z bs tx msg fence first sender Hold _).
exact(YgF a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yj;rewrite High;[exact Gas|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact Bank|rewrite Yq by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End Qbgv.

Module Qbgw.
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
Import QY QT QU QcK QcW QZ QafM QbF Qap QQ QZK QgB QoL Qmh QiX Qj4 QN Qbh QgS Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yelp(s opened entry:S)m ca ev rec child cr gas bank:
mapped s ->Y7 s ->Ybd s ->YG ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yj s m 32=panSem.Word ca ->
Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YHY cr a ->memory entry a=memory opened a) ->
Yj s m 40=panSem.Word gas ->Yj s m 48=panSem.Word bank ->
Yj entry child 32=panSem.Word(n2w 0) /\spendable entry child=w2n gas.
Proof.
intros M A Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep Gas Bank.
pose proof A as(hp & fp & sp & (Hp & Fp & Sp) & Ord).
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:YaL s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:YpE s)by(exists rec;exact Prev).
pose proof(YFz s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybo s m 120)Open)as CodeRoom.
destruct(YcRb s opened ev(n2w 2)m _ M A Ev Cont Kind Msg Open)
as(ch & [= <-] & _ & Fc & Zero & _).
destruct(Ycnq s opened ev(n2w 2)m fp m _ gas bank _ M Ev Cont Kind Msg Fp Ptr Low(N.le_refl _)Room
(Ybo s m 120)CodeRoom Gas Bank Open)as(ch & _ & [= <-] & _ & Cut & _ & Charge & _).
destruct(YcRc s opened ev(n2w 2)m fp m _ gas bank _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room
(Ybo s m 120)CodeRoom Gas Bank Open)as(ch & [= <-] & _ & _ & _ & Spill).
pose proof(YFR s opened _ M A Open Logic.I)as Post.
destruct(YSh s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybo s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
assert(Fields:forall i,i<280 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j & Small & Eq);apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
split;[rewrite Fields by lia;exact Zero|].
unfold spendable,Ybh;rewrite !Fields by lia;rewrite Charge,Spill;change(w2n gas+0=w2n gas);lia.
Qed.
End Qbgw.

Module Qbgx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QasW QY Qel Qgw Qga QcW QZ Qap QaE QrU Qag QN Qbh QgS.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YeMA(s en head last fin:S)ev rec m c r kind:
YG ev ->w2n rec+104<=w2n ev ->w2n m+176<=w2n rec ->
YG c ->w2n r+104<=w2n c ->w2n c+280<=w2n m ->
kind<>n2w 0 ->Yiq head r ev rec kind m ->
Yj head c 32=panSem.Word(n2w 0) ->
(forall a,w2n m<=w2n a ->memory head a=memory en a) ->
Yx fin=Yx last ->
YdV s en ev rec ->Ydp en ev ->
spendable en ev+spendable head c+2<=spendable s ev ->
(YD last c /\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c /\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yaoo c a ->Yen c r a ->memory last a=memory head a)) ->
YlF s fin ev rec.
Proof.
intros Fr Gap Below Fc Sep EndC Kind Link Zero High End Obs Len Credit(Al & Cl & Paid & Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->
a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yq by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280 /\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+ rewrite Eq,Yq in L by lia;lia.
+ rewrite Eq,Yq in H by lia;lia.
+ apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yq in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yj fin ev i=Yj en ev i).
{ intros i I;apply Above;rewrite Yq by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite Yq by lia;lia|lia].
- split;[apply(Yrs en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,kind,m.
unfold YD;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[exact Kind|]]]]]].
split.
+ assert(K:forall i,i<104 ->i<>32 ->Yj fin r i=Yj head r i).
{ intros i I Ne;apply Ext;[rewrite Yq by lia;lia|left;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Yiq;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
+ split.
* apply Ycnz;unfold Yj;rewrite Ext;[exact Zero|rewrite Yq by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
* assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybh;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybh,Yj;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
lia.
Qed.
End Qbgx.

Module QdxT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi QhC Qbgv QzY QSu QEr Qba4 QaDC Qbgw QSv Qa09 QE0 QavU QasW Qbgx QaRX QaRb QakG QeD Qb9 Qvg QeH Qas QY Qgw Qan Qga QaK QZ QbF Qap Qbg Qaj QaD QbK QQ Qa6 Qab Qai QJ QaW Qac Qag Qaa QN QdY QG QgS Qbl Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yb4 x bs tx msg fence first ca).

Theorem Yijf input ctxt s0 k d kb post last ev rec ca o gas lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yz,d))) ->w2n YF<=w2n bs ->
Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Ydp post ev ->
aligned 3 ca ->w2n msg+176<=w2n ca ->Yp7 o ->
Yb4p s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
YdV s post ev rec ->spendable post ev+2<=spendable s ev ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF s last ev rec).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit.
destruct(Yigd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce)
as[(ex & Err & Ev & Cur & Em & Obs & Length & Debit)|
(z & done & m & bank & rv & sender & sp & Ret & Reach & Eval & Back & Tbl & K & Cm & Kind & Sc & Sp & Room & Cap &
Off & Size & Ca & Target & From & Sender & Ptr & Low & Below & Gas & Bank & Ez & Cz & Empty & Obs & Length & Budget)].
{ left;exists ex;refine(conj Err(conj Ev(conj Cur(conj Em(conj _(conj Length _)))))).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- lia. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(YaAy Yz d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ & Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Sep & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.

destruct(Yelp op opened entry m ca ev rec child cr gas bank Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other
ltac:(unfold Yj;rewrite Me;exact Gas)ltac:(unfold Yj;rewrite Me;exact Bank))as(Zero & Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ refine(YgF z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya1 z op bs tx msg fence first E owns Rt)). }
assert(Start:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(Ybh9 input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YeMA s z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)
Record Zero Upper(eq_trans(f_equal(@Yx _)Back)End)_ Length _ Paid).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- rewrite Total;lia.
Qed.
End Entry.
End QdxT.

Module Qbgy.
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
Import QbDf QaVk QZi QUL Qa3a QdxT QavU QasW QaXW QWp QbSR QeD QcuN Qvg QcIS Qas QY QT QU Qgw Qb8 Qan Qga QaK Qap Qaim QaD Qbr QQ Qa6 Qai QJ QaW Qac QbA Q9n Qaa QaR QN QG QgS.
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

Lemma YeBG(initial t:S)ev rec r:
mapped initial ->YG ev ->w2n rec+104<=w2n ev ->Yaw initial ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,initial)=(r,t) -> YNT initial t ev rec \/YaqI initial t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(Ydae _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code initial),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs initial);exact M).
pose proof(YIL ev rec initial u Eq St)as A.
change(evaluate(YHU,u)=(r,last))in Rej.
assert(Fl:YaU r)by(destruct Flow as[(v & ->)|(v & ->)];[exact Logic.I|reflexivity]).
pose proof(YaxV ev rec Fr Gap _ u last 2 _ reject_push_effect Mu(proj1(proj1 A))Rej Fl)as B.
pose proof(YaJj _ u last ev rec 2 r reject_push_effect Mu Fr Gap(proj1(proj1 A))Rej Fl)as Len.
split;[exact(proj1(YvY ev rec initial u t A(YvY ev rec u last t B
(YIL ev rec last t Exit(proj1(proj1 B))))))|].
change(Yj(Yl t)ev 32=Yj(Yl initial)ev 32 /\spendable(Yl t)ev<=spendable(Yl initial)ev).
rewrite Exit,<-Eq;split;[exact Len|].
change(spendable last ev<=spendable u ev).
destruct Flow as[(v & ->)|(ex & ->)].
- rewrite(YeZi u last ev rec v Mu Fr(proj1(proj1(proj1 A)))Rej);reflexivity.
- rewrite(YeZj u last ev rec ex Mu Fr(proj1(proj1(proj1 A)))Rej);reflexivity.
Qed.

Theorem YiiQ input ctxt s0 k sys lower kb ev rec(x z last d:S)ca o ls rt val addr:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Yl d=Yl s ->w2n msg+176<=w2n ca ->
Ya post(strlit "contract_address")ca ->Ywu post(Y8(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
(exists owns,YZ post bs tx msg fence first owns /\owns ca 24) ->
Ydp post ev ->YdV s post ev rec ->spendable post ev+2<=spendable s ev ->
evaluate(after_sender,post)=(o,last) ->
YNT post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\YqH s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\YlF s last ev rec).
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow
Eq CaLow LocalKey Safe L Held Len Prior Credit Run.
destruct(YeBG post last ev rec o M Fr Gap(proj1(proj2(proj1(proj1 L))))Flow Run)as[Bad|Warm];[now left|].
pose proof(Yc3H s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Dispatch Body)U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St
Before After LocalKey Safe L Flow Held Warm))as Alive.
destruct(Yifo s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls rt val addr
C Ent A Key D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive)as[Bad|(gas & Nonce)];[now left|].
right;exact(Yijf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D(Yn _ _ _ _ _ _ Sys Dispatch)Body U P(N.le_trans _ _ _ Time(YaN _ _ _ _ Dispatch))
Floor Eq Layout Order Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit).
Qed.
End Loss.
End Qbgy.

Module Qbgz.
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
Import asm.
Import Qa3a QblI QEr QavU QasW QbSR Qba3 QaM1 QeL QU Qgw Qga Qap QCD Qbr QQ QEi Qer Qac QN QgS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdpX(s post last:S)ev rec r:
Yp7 r ->YdV s post ev rec ->Ydp post ev ->spendable post ev<=spendable s ev ->
YNT post last ev rec ->YT3 s last ev rec r.
Proof.
intros Flow Prior Len Credit((Stack & Obs) & Size & Debit).
pose proof(proj1 Stack)as(Ev & Cur & Em & _).
assert(Seen:YdV s last ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(Yrs post last ev Len Size)as Align.
destruct Flow as[(v & ->)|(ex & ->)].
- change(YlF s last ev rec);split;[exact Seen|split;[exact Align|left;split;[exact Ev|split;[exact Cur|lia]]]].
- change(YqH s last ev rec);refine(conj Ev(conj Cur(conj Em(conj Seen(conj Align _)))));lia.
Qed.

Lemma YelT(s post last u mid t:S)ev rec v r:
mapped mid ->YG ev ->w2n rec+104<=w2n ev ->Yp7 r ->
YdV s post ev rec ->Ydp post ev ->spendable post ev<=spendable s ev ->
Yl mid=Yl last ->
evaluate(QCD.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,t) ->
(YNT post last ev rec \/
(v=ValWord(n2w 1) /\YlF s last ev rec)) ->
YT3 s t ev rec r.
Proof.
intros M Fr Gap Flow Prior Len Credit Frame Tail[Reject|[-> Success]].
- apply(YdpX s post t ev rec r Flow Prior Len Credit).
set(x:=set_var(strlit "started")v(set_locals(locals u)mid))in *.
assert(Mx:mapped x)by exact M.
assert(Fl:YaU r)by(destruct Flow as[(w & ->)|(ex & ->)];[exact Logic.I|reflexivity]).
assert(Rx:YNT post x ev rec)by(change(YNT post(Yl mid)ev rec);rewrite Frame;exact Reject).
destruct Rx as(B & Size & Bound).
split;[exact(Yfad x t post ev rec r Mx Fr Gap B Tail Fl)|].
split;[exact(eq_trans(YaJj _ _ _ _ _ _ _ started_tail_checked Mx Fr Gap(proj1 B)Tail Fl)Size)|].
assert(Static:Yd9(effect_function Yyp 1)QCD.after_started=true)by reflexivity.
rewrite(proj2(YbuX _ _ _ ev rec _ _ Static Mx Fr(proj1(proj1 B))Tail Fl));exact Bound.
- destruct(Yhat(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))t r ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)
as(Exit & w & ->).
change(YlF s(Yl t)ev rec);rewrite Exit.
change(YlF s(Yl mid)ev rec);rewrite Frame;exact Success.
Qed.
End Qbgz.

Module QcIY.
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
Import Qa5y QLy Qbrw Q0F Qbrx QhC QdxN QEr Qbgy Qbgz QWp QaE6 QbjQ Qa9J Q4v QeD Qvg QaM1 Qas QY QT Qke Qau Qgw Qb8 Qqa Qan Qga QaK QaE Qaj QaD QawO QbY QUu QaM QQ Qa6 Qab Qai QJ Qac Qaa QaR QN QG QgS.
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

Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).

Theorem Yigz input ctxt s0 k sys lower kb(d h pre u mid t:S)second r ls rt o ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->Yaw s ev rec ->Yp7 r ->
let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid t r ->
Ready s h pre second ->evaluate(Yby,en)=(o,mid) ->Yp7 o ->
Ybjj en mid ev bs tx msg fence first o ->
YdV s pre ev rec ->Ydp pre ev ->spendable pre ev+2<=spendable s ev ->
YT3 s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Body Flow Get Prior Len Budget.
pose proof(Yn _ _ _ _ _ _ Dispatch Via)as Handler.
destruct Setup as(ev0 & rec0 & Fr & Gap & Stack0 & PreStack & Slot & _ & _ & _ & (Current & _) & _ & _ & LivePre & Early & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev & Cur & _).
unfold YD in E0,Ev;rewrite Ev in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
destruct Get as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold Yj in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).

destruct(YigC s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(Obs & Size & Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in *.
assert(Seen:YdV s post ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(Yrs pre post ev Len Size)as AlignPost.
assert(Credit:spendable post ev+2<=spendable s ev)by(rewrite Debit;exact Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
destruct(YaT9 h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
pose proof BeforeAlloc as((_ & _ & (((RM & _) & _) & _) & _) & _).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Dispatch))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).

pose proof(ex_intro _ more(conj Rp(Ext ca 24 Own)):exists owns,YZ post bs tx msg fence first owns /\owns ca 24)as Held.
pose proof(YaUi prior post bs tx msg fence first ca pl rows n bo arr log builder RM Hp Align Held)as Known.
pose proof(path_mapped _ _ _ _ Me Xsite)as Mx.
pose proof(YiiQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls' rt' val addr
(proj1 Mx)Xentry A OriginKey D Sys Dispatch(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow State(proj1(proj2 Known))LocalKey(Transfer ca Safe)
L Held AlignPost Seen Credit Tail)as Result.
destruct Out as[(ex & -> & Err & Back)|(v & w & Return & Started & Back)].
- rewrite Body in Err;injection Err as ->.
change(YT3 s(Yl t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0 & _ & Fault)|(Bad & _)]];[|exact Fault|discriminate Bad].
exact(YdpX s post last ev rec _ Flow Seen AlignPost ltac:(lia)Reject).
- rewrite Body in Return;injection Return as ->.
change(YT3 s(Yl t)ev rec r);rewrite Back.
refine(YelT s post last u mid w ev rec v r(YP _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(lia)Exit Started _).
destruct Result as[Reject|[(ex & Bad & _)|(Ok & Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right.
Qed.
End Loss.
End QcIY.

Module Qc2k.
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
Import QaJh QLy Q0F QcIY QEr QavU QWp QaE6 Qa9J Q4v Qvg QaM1 Qas QT Qke Qgw Qb8 Qan Qga QaK QbF QaE Qaj QaD QUu QaM QQ Qa6 Qab Qai QJ Qac Qaa QN QG QgS.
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

Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).

Theorem YigK input ctxt s0 k sys lower kb(d h pre u mid t:S)second r ls rt ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->Yaw s ev rec ->Yp7 r ->
let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->
caller_path YiY(YBE second)u(creation_body second)h ->
QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->
reached(creation_body second)h Yby en ->YZf u en mid t r ->
Ready s h pre second ->
YdV s pre ev rec ->Ydp pre ev ->spendable pre ev+2<=spendable s ev ->
YT3 s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Prior Len Budget.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Via)))as M.
pose proof Setup as(ev0 & rec0 & Fr & _ & Stack0 & ((Ev & Cur & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev0 & Cur0 & _).
unfold YD in E0,Ev0;rewrite Ev0 in E0;injection E0 as <-;rewrite Cur0 in C0;injection C0 as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R: r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e & -> & Err & _)|(v & w & Ok & _)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(YqH s(Yl t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- exact(Yigz s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt o ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Origin Entry At Out Setup Body Flow
(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run)
Prior Len Budget). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

End Loss.
End Qc2k.

Module QcuQ.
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
Import Qbe Qh1 QbnC QEj QHj Qxl QT Qnv Qga QcK QZ Qap QaF QbV Qbr Qp1 QpV QxX QQ QjR QeV Qer Qab QJ Qag QbA Qj6 QN Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.


Import Qazp QbzZ Qb3Z QavU Qy3 Qij QiY QWu QaE QgS Qbh QY Qh7.

Definition Ya5b f:=arithmetic_reader 5 f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "stack_pop").
Lemma Yjbj {F}(h t:state 64 F)stmt ev r:
Yj7(fun _=>false)(effect_function Ya5b 5)stmt=true ->
mapped h ->YG ev ->YD h ev ->
evaluate(stmt,h)=(r,t) ->YaU r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YD x ev /\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y E;unfold Q,YD,spendable,Ybh,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(Same x z E)).
refine(proj2(Yzp _ h Q T _(Yoq _ _ Q T Ya5b _ M 5)M(fun _=>false)_ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E & I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold Ya5b in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(YbDT ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(Yafp(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+ apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
* destruct(YbKS _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V & J).
exact(conj V(N.le_trans _ _ _ J I)).
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qy3.YaX9)as ->.
exact(Same x z(YNo(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
- intros;discriminate.
Qed.
Lemma Ygag {F} stmt(e y o:state 64 F)ev rec r:
Yj7(fun _=>false)(effect_function Ya5b 5)stmt=true ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->
Ylv o ev rec e ->evaluate(stmt,e)=(r,y) ->YaU r ->Ylv o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=Ylv o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I & L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(Yrs x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(Yzp _ e Q T _(Yoq _ _ Q T Ya5b _ M 5)M(fun _=>false)_ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ya5b in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+ exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(YazC _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(YazC _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
- intros;discriminate.
Qed.
End QcuQ.

Module QbgA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcjT QbnC Qazp QavU QWp QSD Qb31 QaAU QUK Qvg QcIV QcjX QbDq Qcbd Qas Qxq QjN Qxl QT Qb8 Qga Qap Qbu QaE Qgx QbQ QaD Qp1 Qkl QaM QQ QeV Qer QJ Qac Qag QN QgS QahO QRJ Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import QcuQ QLy Qa5I Q0F QUu Qaxv Qaa Qa5y Qab.

Import Qcbg QVK.
Definition Yd9r second:=before_mark YiY(Y6g second).
Definition Ygac second:=before_mark YalY(creation_prefix second).
Lemma Yjbk second:prefix_target YalY[] (creation_prefix second)=Some(Yd9r second).
Proof. destruct second;reflexivity. Qed.
Lemma YeAk second:
Yj7(fun _=>false)(effect_function Ya5b 5)(Ygac second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma Yhza second:evm_free Yeu(Yd9r second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.

Theorem YfJR {F}(s h t:state 64 F)second ev rec err:
Yl h=Yl s ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ylv s ev rec s ->evaluate(creation_prefix second,h)=(Some(Exception evm_tag err),t) ->
YqH s t ev rec.
Proof.
intros H M Fr Gap View Run.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
pose proof(YGW s s h ev rec(f_equal(@Yx _)H)View)as Start.
destruct(YCt _ _ _(Yjbk second)_ _ _ _ _ _(reached_root _ h)Run)as[Early|(v & last & Init & Site & Body)].
- pose proof(Ygag _ h t s ev rec _(YeAk second)Mh Fr Gap Start Early eq_refl)as
(((((Ez & Cz & Em & _) & _) & Obs) & _) & Al).
pose proof(Yjbj h t _ ev _(YeAk second)Mh Fr(proj1(proj1(proj1(proj1(proj1 Start)))))Early eq_refl)as Pay.
change(spendable t ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))).
- exfalso;exact(Yjh(Yd9r second,v)(proj1(path_mapped _ _ _ _ Mh Site))(Yhza second)_ _ Body err eq_refl).
Qed.

Lemma YcM1 {F}(s h next:state 64 F)second ev rec:
Yl h=Yl s ->mapped h ->YG ev ->w2n rec+104<=w2n ev ->
Ylv s ev rec s ->
caller_path YalY(Y6g second)next(creation_body second)h ->
Ylv s ev rec next.
Proof.
intros H M Fr Gap View To.
destruct(Yz9 _ _ _ _ _ To)as(z & Exec & Same).
assert(Id:before_mark YalY(creation_body second)=Ygac second)
by(destruct second;reflexivity).
rewrite Id in Exec.
pose proof(YGW s s h ev rec(f_equal(@Yx _)H)View)as Start.
exact(YGW s z next ev rec(f_equal(@Yx _)(eq_sym Same))
(Ygag _ h z s ev rec None(YeAk second)M Fr Gap Start Exec Logic.I)).
Qed.
End QbgA.

Module QcIZ.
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
Import Qazp QPl QaeS QY Qga Qap Qag QN Qbh QgS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiRX(s x z:S)hp stop ev rec:
fresh_output x z hp stop ->YG ev ->w2n rec+104<=w2n ev ->
Ylv s ev rec x ->Ylv s ev rec z /\spendable z ev=spendable x ev.
Proof.
intros Out Fr Gap(((St & Obs) & Buf & Arena) & Len).
destruct(YjR x ev rec 112 Fr Gap St eq_refl)as(_ & _ & _ & Level & Cell).
destruct(YbZA x z hp stop ev rec Out Fr Gap x _ Level Cell Buf Arena)as((Sz & _) & Bz & Az & Rec).
pose proof(YdwY x z hp stop ev rec Out Fr Gap)as Slots.
split.
2:{ unfold spendable,Qbh.Ybh;rewrite !Slots by lia;reflexivity. }
refine(conj(conj(conj Sz _)(conj Bz Az))(Yrs x z ev Len(Slots 32 ltac:(lia)))).
intros a W;rewrite <-(Obs a W);destruct W as[[(i & I & ->)|Hi]_].
- exact(Rec i ltac:(lia)).
- apply(fresh_high _ _ _ _ Out);destruct Fr as(L & _);change(scratchStart<=w2n ev)in L;lia.
Qed.
End QcIZ.

Module Qc2l.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbih QbKt QT QU QaaC QUu QaM QQ Qab QJ Qag QN Qad Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi.
Lemma YihF(x u:S)mark target k size f args tail:
mapped x ->fills_output k size f args=true ->
mark(output_pair k size f args tail)=false ->
mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->
caller_path mark target u(output_pair k size f args tail)x ->
exists hp en b ls rt val z mid,
Yo x hp /\w2n(Yaa hp size)<=w2n Yy /\
(w2n hp<=w2n Yy ->w2n hp+w2n size<=w2n(Yaa hp size)) /\
memory en=memory x /\globals en=globals x |+(strlit "heap_ptr",ValWord(Yaa hp size)) /\
memaddrs en=memaddrs x /\be en=be x /\Ya en k hp /\
mapped en /\QJ.entry_call en f args b ls rt /\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) /\
Yx mid=Yx z /\
reached(output_pair k size f args tail)x(panLang.Call(Some(None,None))f args)en /\
reached(output_pair k size f args tail)x tail mid /\
caller_path mark target u tail mid.
Proof.
intros M Fill Off1 Off2 Path.
destruct(Ya8q mark target u x k One(strlit "alloc")[panLang.Const size]_ Off1 Path)
as(b & ls & rt & v & y & (vs & A & L & _) & B & More & Visit).
injection A as <-.
assert(Fd:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st y size v(proj1 M)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
set(en:=set_var k(ValWord hp)(set_locals(locals x)y))in *.
destruct(Y0Q _ _ _ _ _ _ More Off2)as(mid & Write & Rest).
destruct(YbI _ _ _ _ _ Write Logic.I)as(ws & p & l & sh & val & z & Args & Look & Run & _ & End).
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Args,Look,Z in Write;discriminate Write. }
exists hp,en,p,l,sh,val,z,mid.
refine(conj Ptr(conj Limit(conj Room(conj Mem(conj G(conj D(conj Byte(conj _(conj(path_mapped _ _ _ _ M Visit)(conj _(conj Run(conj _(conj _(conj _ Rest)))))))))))))).
- unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- exists ws;auto.
- rewrite End;reflexivity.
- exact(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Write)).
Qed.
End Qc2l.

Module Qc2m.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp Qbub Qbrv Qbih QcIZ Qc2l QPl QbjO QY Qqa Qan Qap QbY QUu QaM QQ QJ QN Qbh QgS Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Lemma YfKr(s x u:S)mark target k size f args tail ev rec:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Ylv s ev rec x ->
fills_output k size f args=true ->
(size=n2w 24 -> Scratch x /\forall hp,Yo x hp ->w2n YF<=w2n hp) ->
mark(output_pair k size f args tail)=false ->
mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->
caller_path mark target u(output_pair k size f args tail)x ->
exists mid,reached(output_pair k size f args tail)x tail mid /\
caller_path mark target u tail mid /\Ylv s ev rec mid /\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Fill Floor Off1 Off2 Path.
destruct(YihF x u mark target k size f args tail M Fill Off1 Off2 Path)
as(hp & en & b & ls & rt & val & z & mid & P & Cap & Fit & Mem & Gl & D & B & Key & Me & Enter & Run & Same & At & Visit & Rest).

destruct(proj2(proj2(proj1 View)))as(q & fp & sp & (H & _) & _ & Top & _).
pose proof(Yc7 x hp q P H)as Eq;subst q.
pose proof(Fit Top)as Room.
assert(Out:fresh_output x z hp(Yaa hp size)).
{ destruct(YaLU en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(YaSR x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yaa hp size)).
{ change(Yo en(Yaa hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(YaRu e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- destruct(Floor eq_refl)as(Scr & Low).
refine(Ybdd e z hp(Yaa hp(n2w 24))val Me _ Ptr ltac:(unfold Yaa;apply aligned_align) (Low hp P)Room Cap Dest Run).
change(Scratch en);unfold YbY;rewrite Gl,!FLOOKUP_UPDATE;exact Scr.
- destruct(Floor eq_refl)as(Scr & Low).
refine(Ybdc e z hp(Yaa hp(n2w 24))val Me _ Ptr ltac:(unfold Yaa;apply aligned_align) (Low hp P)Room Cap Dest Run).
change(Scratch en);unfold YbY;rewrite Gl,!FLOOKUP_UPDATE;exact Scr. }
destruct(YiRX s x z hp _ ev rec Out Fr Gap View)as(V & Debit).
exists mid;refine(conj Visit(conj Rest(conj(YGW s z mid ev rec Same V)_))).
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Same:memory mid=memory z);exact Debit.
Qed.
End Qc2m.

Module QdxU.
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
Import Qnr Qazp QLx QEj QcIR Qci QhS Qap Qa0 QpV QaM QQ Qbp Qab QaMl QaH QJ QkZ QN SiteEm QG Qay QgS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qc2m Qbw3 Qa5I Qbih Q0F Qa5y Qaxv QUu Qaa QaaC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Yer1(second:bool) :prog 64:=
match Y6g second with
|DecCall _ _ _ _(Seq _(Seq _ tail))=>tail
|Seq _ tail=>tail
|_=>panLang.Skip end.
Definition Yek0 second:=
Seq(discard "extend_memory"[RField 1(Var Local(strlit "x"))])(Yer1 second).
Definition YkXP:list(exp 64):=[Var Local(strlit "saltv");Var Local(strlit "salt")].
Lemma YiiE(s x u:S)second ev rec:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Ylv s ev rec x ->
caller_path YKv(YS2 second)u(Y6g second)x ->
exists mid,reached(Y6g second)x(Yek0 second)mid /\
caller_path YKv(YS2 second)u(Yek0 second)mid /\
Ylv s ev rec mid /\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Path;destruct second.
- exact(YfKr s x u YKv(YS2 true)(strlit "salt")(n2w 32)(strlit "u256_to_be32")
YkXP(Yek0 true)ev rec M Fr Gap View eq_refl ltac:(discriminate)eq_refl eq_refl Path).
- exists x;exact(conj(reached_root _ _)(conj Path(conj View eq_refl))).
Qed.

Theorem Yigp(start s x u:S)second ev rec:
mapped start ->reached QG.entry_call start(Y6g second)x ->
YG ev ->w2n rec+104<=w2n ev ->Ylv s ev rec x ->
caller_path YKv(YS2 second)u(Y6g second)x ->
exists mid,reached(Y6g second)x(Yer1 second)mid /\
caller_path YKv(YS2 second)u(Yer1 second)mid /\
Ylv s ev rec mid /\spendable mid ev<=spendable x ev.
Proof.
intros M At Fr Gap View Path.
destruct(YiiE s x u second ev rec(path_mapped _ _ _ _ M At)Fr Gap View Path)
as(y & Visit & Tail & V & Pay).
destruct(Y0Q _ _ _ _ _ _ Tail eq_refl)as(mid & Expand & Rest).
pose proof(Yn _ _ _ _ _ _ At Visit)as Hit.
destruct(Ybrl start y mid s ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap V Expand)
as(_ & W & Low).
rewrite Pay in Low.
exists mid;exact(conj(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Expand))(conj Rest(conj W Low))).
Qed.
End QdxU.

Module Qc2n.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qazp Qbub Qbrv Qbih QcIZ Qc2l QPl QbjO QY Qqa Qan Qap QbY QUu QaM QQ QJ QN Qbh QgS Qad Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qag.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Import Qc2m Qa5y Q0F Qab QaFA Qbe QbKt QUu.

Definition Ye38(q:prog 64):=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]q.
Lemma Yg0x(x y:S)mark tail:
mapped x ->mark(Ye38 tail)=false ->mark tail=true ->
caller_path mark tail y(Ye38 tail)x ->Yx y=Yx x.
Proof.
intros M Off Stop Path.
destruct(Ya8q mark tail y x(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]tail Off Path)
as(b & ls & rt & val & mid & (vs & Args & Look & _) & Run & More & Visit).
pose proof(YY8 _ _ _ _ _ _ More(at_mark _ _ _ Stop))as ->.
rewrite(proj1 M)in Look.
exact(YbP 5(strlit "sat_word")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))mid _(proj1 M)Run).
Qed.

Definition YfnH second:=match YS2 second with
|DecCall _ _ _ _(Seq(panLang.Call _ _ args)_)=>args|_=>[]end.
Definition address_tail second:=if second:bool then YBE true else Ye38(YBE false).
Definition YfnT(second:bool):=if second then strlit "compute_create2_contract_address" else strlit "compute_contract_address".

Theorem YfJs(s x u:S)second ev rec:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Ylv s ev rec x ->
Scratch x ->(forall hp,Yo x hp ->w2n YF<=w2n hp) ->
caller_path YiY(YBE second)u(YS2 second)x ->
Ylv s ev rec u /\spendable u ev=spendable x ev.
Proof.
intros M Fr Gap View Layout Floor Path.
assert(Shape:YS2 second=output_pair(strlit "ca")(n2w 24)(YfnT second)(YfnH second)(address_tail second))
by(destruct second;reflexivity).
rewrite Shape in Path.
destruct(YfKr s x u YiY(YBE second)(strlit "ca")(n2w 24)
(YfnT second)(YfnH second)(address_tail second)ev rec M Fr Gap View
ltac:(destruct second;reflexivity)(fun _=>conj Layout Floor)eq_refl eq_refl Path)as(mid & Visit & Tail & V & Pay).
assert(Same:Yx u=Yx mid).
{ destruct second.
- pose proof(YY8 _ _ _ _ _ _ Tail(at_mark YiY(YBE true)mid eq_refl))as ->;reflexivity.
- exact(Yg0x mid u YiY(YBE false)
(path_mapped _ _ _ _ M Visit)eq_refl eq_refl Tail). }
split;[exact(YGW s mid u ev rec Same V)|].
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst Same:memory u=memory mid);exact Pay.
Qed.
End Qc2n.

Module Qa5J.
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
Import QaJh QLy Q0F QcIY QEr QavU QWp QaE6 Qa9J Q4v Qvg QaM1 Qas QT Qke Qgw Qb8 Qan Qga QaK QbF QaE Qaj QaD QUu QaM QQ Qa6 Qab Qai QJ Qac Qaa QN QG QgS.
Import Qc2k QbgA Qazp Qa5I Qap QVK Q7p QWA.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Import Qcbg QdxU Qc2n Qa5y Qaxv Qa8z QaFA QQM Qbu Qjr Qah QbY Qae Qad QbX5 Qqa QdL QQd Qa61 QcIZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>YbY x Yc3 Yc2 YF).

Definition Ya1V(s h:S)second ev rec:Prop:=
forall next x,caller_path YalY(Y6g second)next(creation_body second)h ->
caller_path YKv(YS2 second)x(creation_body second)h ->
caller_path YKv(YS2 second)x(Y6g second)next ->
Ylv s ev rec next ->Ylv s ev rec x /\spendable x ev<=spendable next ev.

Import Q44 Qag QY.
Lemma YcML(start s h:S)ev rec:
mapped start ->reached QG.entry_call start(creation_body true)h ->
YG ev ->w2n rec+104<=w2n ev ->Ya1V s h true ev rec.
Proof.
intros M At Fr Gap next x Early To More View.
pose proof(cut_path_reaches _ _ _ _ _ Early)as First.
destruct(Yigp start s next x true ev rec M(Yn _ _ _ _ _ _ At First)Fr Gap View More)
as(mid & Visit & Tail & Vm & Paid).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ First Visit)))as Mm.
destruct(YS3 _ _ _ _ _ _ _ _ Tail eq_refl)as(v & Val & Path).
pose proof(Yg0x(set_var(strlit "msg")v mid)x YKv(YS2 true)Mm eq_refl eq_refl Path)as E.
change(Yx x=Yx mid)in E.
split;[exact(YGW s mid x ev rec E Vm)|].
unfold spendable,Qbh.Ybh,Yj;rewrite(f_equal fst E:memory x=memory mid);exact Paid.
Qed.

Theorem YihK(start s h u next pre:S)second ev rec bs pl rows n bo arr tx log buf address msg fence first lo:
mapped start ->reached QG.entry_call start(creation_body second)h ->
Scratch h ->w2n YF<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
caller_path YiY(YBE second)u(creation_body second)h ->
caller_path YalY(Y6g second)next(creation_body second)h ->
Ylv s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->
YasR bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->
Ya1V s h second ev rec ->
YdV s pre ev rec /\Ydp pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Floor Fr Gap Stack Path Early View Exec Ready Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>YiY p ||YKv p) [] (creation_body second)=Some(YS2 second))
by(destruct second;reflexivity).
destruct(YSF _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x & To & Rest).
assert(Cut2:prefix_target(fun p=>YKv p ||YalY p) [] (creation_body second)=Some(Y6g second))
by(destruct second;reflexivity).
destruct(YSF _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y & To2 & More).
pose proof(YY8 _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")YRw(creation_body second)=true /\
keeps_key(strlit "keccak_pad")YRw(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yam _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yam _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold YbY;rewrite A,B;exact ScratchH. }

destruct(Yz9 _ _ _ _ _ To)as(prior & Prior & Same).
assert(Id:before_mark YKv(creation_body second)=creation_cut true second)by(destruct second;reflexivity).
rewrite Id in Prior.
destruct Ready as(ev0 & rec0 & _ & _ & Stack0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & PriorLive & _).
pose proof(proj1 Stack0)as(E0 & C0 & _);pose proof(proj1 Stack)as(Ev & Cur & _).
unfold YD in E0,Ev;rewrite Ev in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(Low:forall hp,Yo x hp ->w2n YF<=w2n hp).
{ intros hp P.
pose proof(PriorLive prior Prior)as((_ & _ & (Ix & _) & _) & _).
destruct(YzW prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q & old & fresh & warm & (H & _ & _ & T & F & A & Top & FH & _) & _).
unfold Yo in H;rewrite(f_equal globals Same:globals prior=globals x)in H.
pose proof(Yc7 x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct(YfJs s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(Yz9 _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(YdV s(Yl pre)ev rec /\Ydp(Yl pre)ev /\
spendable(Yl pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qa5J.

Module Qcbh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qa61 QDj Qbub Qbrv QbX8 QbX5 QLy QaPg QbKc Qbru QbGM Q8v QJ3 QWp QarQ QSD Qaxv Qaw8 QeD QKJ Qa9H Qbua QaAU QUK Qvg Qadi Qas QY Q44 QT Qah QU Qkb Qau Qel Qb8 Qan QaK QZ Qap Qak QaE QbQ Qaj QaD Qhk QhE QawO QbY QUu Qbr Qkl QQ Qa6 QeV QOR Qab Qai Qao QJ Qac Qaa Qjr QN QG Qhz Qam Qaw.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Import ListNotations.




Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbYw Qbgm.
Import QaM Qag Qa7 Qc2h Qc2i Qa5y Q0F Q8v Qaxv QaPg QQM Qbu QVK QDj QaeS.
Import Qc2j Qa5I Qcbg Qa5J Qa8z Qbw3 QaFA QbKt QaaC Qazp Qga Qa0 QY Qbh QgS Q44.
Section Loss.

Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).


Theorem Yifm input ctxt s0 k sys h ev rec lower kb:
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
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->

Yab s ev ->Y7 s ->Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Ya1V s h false ev rec.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init next x Early To More View.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Handler)as At.
assert(Cut:prefix_target(fun p=>YKv p ||account_mark p) [] (creation_body false)=Some YbER)
by reflexivity.
destruct(YSF _ _ _ _ _ _ _ To Cut eq_refl)as(y & ToY & Bind).
assert(First:prefix_target(fun p=>account_mark p ||YalY p) [] (creation_body false)=Some(Y6g false))
by reflexivity.
destruct(YSF _ _ _ _ _ _ _ ToY First eq_refl)as(z & ToZ & Rest).
pose proof(YY8 _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y0Q _ _ _ _ _ _ Rest eq_refl)as(mid & Extend & DecMsg).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(Ybrl start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm & Vm & Paid).
destruct(YS3 _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v & ReadMsg & Last).
pose proof(YY8 _ _ _ _ _ _ Last(at_mark account_mark YbER(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Ya8q YKv(YS2 false)x y(strlit "a")One(strlit "get_account")[YRW](YS2 false)eq_refl Bind)
as(p & ls & rt & val & out & Entry & Run & Final & _).
pose proof(YY8 _ _ _ _ _ _ Final(at_mark YKv(YS2 false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YigF s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init y p ls rt val out ToY Entry Run)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yj x ev i=Yj mid ev i).
{ intros i Bound;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qbh.Ybh;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _)_)(Yrs mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj2(proj1(proj1 LiveOut)))).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi]_];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Loss.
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
Import alignment.
Import QaJh QLy Q0F QcIY QEr QavU QWp QaE6 Qa9J Q4v Qvg QaM1 Qas QT Qke Qgw Qb8 Qan Qga QaK QbF QaE Qaj QaD QUu QaM QQ Qa6 Qab Qai QJ Qac Qaa QN QG QgS.
Import Qc2k QbgA Qazp Qa5I Qap QVK Q7p QWA Qa5J QbY QawO Qau.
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

Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).

Theorem Yihy input ctxt s0 k sys lower kb(d h t:S)second r ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Launch s ->Yaw s ev rec ->Yp7 r ->
YG ev ->w2n rec+104<=w2n ev ->Ylv s ev rec s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Ready s h pre second) ->
(second=false ->Ya1V s h false ev rec) ->
evaluate(creation_body second,h)=(r,t) ->YT3 s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
Fr Gap View Setup Suffix Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Via)))as M.
destruct(YO0 h t second r M Fl Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & _ & Path & Entry & At & Out)].
- destruct Fl as[(v & ->)|(e & ->)].
+ assert(Cut:prefix_target YiY[] (creation_body second)=Some(YBE second))
by(destruct second;[exact create2_cut|exact Yau3]).
destruct(YgP _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x & last & Path & _).
destruct(Yz9 _ _ _ _ _ Path)as(z & Normal & _).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+ assert(Ms:mapped s)by(change(mapped(Yl s));rewrite <-E;exact M).
exact(YfJR s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(Yz9 _ _ _ _ _ Path)as(z & Normal & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
assert(Act:YD h ev)by(change(YD(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next & Tail & Early & Visit & V & Pay).
pose proof(Setup pre Exec)as Ready0.
pose proof(YcM1 s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Dispatch))as Scratch.
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Via))as AtH.
assert(Middle:Ya1V s h second ev rec).
{ destruct second;[exact(YcML start s h ev rec M0 AtH Fr Gap)|exact(Suffix eq_refl)]. }
destruct(YihK start s h u next pre second ev rec bs pl rows n bo arr tx log buf address msg fence first lo
M0 AtH ScratchH Floor Fr Gap Stack Path Early Start Exec Ready0 Middle)as(Seen & Len & Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(YigK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Path Entry At Out Ready0 Seen Len Budget).
Qed.
End Loss.
End Qcbi.

Module Qcbj.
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

Import Qa67 QoW Qqx QbG2 QaSD QavU QbYv QasW Qr2 Q1H QiF QhR QSD Qtj Qcbc Qcbf Q4v Qvg QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qkl Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaz Qaw.
Import Qcbh Qcbi Qa9J Q8y QEr QaM1 Q0F Qa5J Qazp Qgx Qpx.
Import Qb8 QbQ Qga Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem YeEi lower input ctxt s0 k sys x kb en ev rec(b:word 8)h z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
G x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Y7 x ->List.In(w2n b)[240;241;242;244;245;250] ->
reached YU(dec_clock x)Yz en ->
Yab x ev ->Yl en=Yl x ->
Yaw x ev rec ->Ydp x ev ->
reached Yz en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,z) ->
match r with
| Some(panSem.Return _) =>YlF en z ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->YqH en z ev rec
| _ =>True
end.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).

destruct(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix & (child & cur & aa & ak & Fr & Small & Gap & (E' & R' & _) & L) & _).
pose proof(proj1 Live)as(E & R & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj(proj2(proj1(proj2 Gx)))(proj1(proj2 Read))):
YjB bs pl rows n bo arr tx log buf msg fence first x)as Seed.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in Sys,U,P,Layout.
destruct(List.in_dec N.eq_dec(w2n b)[241;242;244;250])as[Kind|Other].
2:{ assert(Cre:exists second,Yaz(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ cbn[List.In]in Bytes,Other.
assert(Two:w2n b=240 \/w2n b=245)by intuition congruence.
destruct Two as[->| ->].
- exists false;reflexivity.
- exists true;reflexivity. }
destruct Cre as(second & Op).
rewrite Op in Hit,Body.
rewrite Equal in Sep,Bank.
pose proof(YmY bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(YiR _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ycxr bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint
(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Old)))as Setup.
pose proof(Yn _ _ _ _ _ _ Iter Inside)as Disp.
assert(Out:Yp7 r ->YT3(dec_clock x)z ev rec r).
{ intro Flow.
refine(Yihy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower kb en h z second r ev rec D Sys Disp Hit Frame(eq_trans H Frame)U P Time ltac:(lia)
Order Before After TickLayout TickRead Live Flow Fr Gap
(conj(conj(conj Live(fun _ _=>eq_refl))(conj Buffer Arena))Aligned)
(fun pre Exec=>Setup en second h pre None Inside Frame Hit(eq_trans H Frame)Exec Logic.I)_ Body).
intro Is;subst second.
exact(Yifm x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys h ev rec lower kb D Sys(Yn _ _ _ _ _ _ Disp Hit)U P Time ltac:(lia)
Order Before After Layout(path_mapped _ _ _ _(Mx:mapped(dec_clock x)) (Yn _ _ _ _ _ _ Inside Hit))
(eq_trans H Frame)Seed(proj1 Read ev E)Fr Gap Live Buffer Arena Init). }
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(YlF(Yl en)z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(YqH(Yl en)z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Kind.
destruct(List.in_dec N.eq_dec(w2n b)[241;242])as[Value|Quiet].
{ cbn[List.In]in Value.
pose proof(YlHK x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower h(w2n b)ev rec kb z r D Sys
(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Inside Hit))U P Time ltac:(lia)Order
ltac:(intuition congruence) (eq_trans H Frame)Before After Buffer Arena Fr Gap Live Layout Init Seed
(proj1 Read ev E)KeyGap Aligned Body)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(YlF(Yl en)z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(YqH(Yl en)z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Quiet.
pose proof(Ykgw x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
input ctxt s0 k sys lower h(w2n b)z r ev rec kb D Sys
(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Inside Hit))U P Time ltac:(lia)KeyGap Order
ltac:(intuition congruence) (eq_trans H Frame)Body Before After Buffer Arena Mx Fr Gap Live Layout Init Seed Aligned)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(YlF(Yl en)z ev rec);rewrite Frame;exact Out.
- intro Tag;change(YqH(Yl en)z ev rec);rewrite Frame;exact(Out Tag).
Qed.
End Cleanup.
End Qcbj.

Module QcI0.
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

Import Qa67 QoW Qqx QbG2 QaSD QavU QbYv QasW Qr2 Q1H QiF QhR QSD Qtj Qcbc Qcbf Q4v Qvg QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qc6 QaD Qpb QbE Qkl Qa5 QQ QaQ Qa6 Qcy Qab Qai QaH QcO QJ Qac Qaa QN Qkf QG Qay Qaz Qaw.
Import Qcbh Qcbi Qa9J Q8y QEr QaM1 Q0F Qa5J Qazp Qgx Qpx.
Import Qcbj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Definition YgzK(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yq7 head cut ->
YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
YbZK bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).

Theorem YgzL(Extra:S->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->
(forall x,Extra x ->G x /\Yek bs tx msg fence first x /\
Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->
YgzK Extra lower ->
YggB start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;pose proof(Next Seen)as Rest;split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as(Sep & _ & Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx & Read & Old & kb & Layout).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Visit.
refine(Ydgr start x y base credit j pc b M(Yn _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch Bytes _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
exact(YeEi start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z r D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body).
Qed.
End Cleanup.
End QcI0.

Module QbG4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaSD Quj QaIM QblD Q1H Qvi Qj2 QhR Qpx Qax2 Qvp QpE QdA QY QaK Qdi Qa1 Qbj Qca Qak Qcc QbE Qa5 Qcy Qbp Qkv QaH QcO QjA QN Qaq Qkf Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yfk start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yb2Y(s:S):Prop:=
exists ev rec tail,YaK s ev rec tail /\exists l data cap p r b len,
Yj s ev 88=panSem.Word l /\Yj s l 0=panSem.Word data /\
Yj s l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n data<scratchStart /\
List.In(p,r)tail /\Yef s p b len /\~YS data(8*cap)b len.

Definition YgyA(s t:S)j:Prop:=
log_pending s t j bs tx \/
(~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\~Ytl s b /\160<=w2n b<=164 /\Yb2Y s).

Lemma Yj1C(s t:S)j:
Good s ->Head s ->YbHo s t j ->
~Ydyf s t j bs pl rows n bo arr tx log buf address msg fence first lo ->
~YcSj s t j bs tx ->
YgyA s t j.
Proof.
intros Logs(_ & _ & Tail) [Done|(NC & pc & b & Pc & Fetch & NE & NS & W)]NoLog NoAct.
{ left;now left. }
destruct(classical_dec(160<=w2n b<=164))as[Range|Off].
- right;refine(conj NC(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj NE(conj NS(conj Range _)))))))).
destruct(classical_dec(Yb2Y s))as[C|C];[exact C|].
exfalso;apply NoLog;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Range|right]]]].
set(en:=Ybj(Ya2 s)pc).
apply(YhwB en bs pl rows n bo arr tx log buf address msg fence first lo
(proj1(Yvi bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Logs))).
intros ev rec tail(E & K & Ch).
assert(Chain:YaK s ev rec tail)by
exact(conj E(conj K(Yim en s _ _ _ eq_refl Ch))).
split.
+ change(YSa s ev tail).
intros l data cap Slot Data Cap Small Low p r base len In Rel.
destruct(classical_dec(YS data(8*cap)base len))as[A|A];[exact A|].
exfalso;apply C;exists ev,rec,tail;split;[exact Chain|].
exists l,data,cap,p,r,base,len;exact(conj Slot(conj Data(conj Cap(conj Small(conj Low(conj In(conj Rel A))))))).
+ exact(YalB s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Tail ev rec tail Chain)).
- left;right;split;[exact NC|exists pc,b].
refine(conj Pc(conj Fetch(conj NE(conj NS _)))).
assert(Reject:~((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/
(w2n b=71 /\selfbalance_ready(Ybj(Ya2 s)pc)bs tx))).
{ intro H;apply NoAct;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch H))]. }
split.
+ apply YcrJ;[apply Yf2v;[exact W|..];tauto|exact Off].
+ intros Eq Ready;apply Reject;right;right;split;[exact Eq|intros ev Act;exact(Ready ev Act)].
Qed.

Definition YcuB:Prop:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut ->
Yln x ->Head(dec_clock x) ->YbL start x ->
source_work YI YU(dec_clock x)=Some j ->
YgyA(dec_clock x)y j ->Head y /\YbL start y.

Lemma Ygyy:
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Good x) ->
YcuB ->Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Earlier Step x y j Pr On Run Next Time Meter Sep Bank Work Pending ExLog ExAct.
apply(Step x y j Pr On Run Next Time Meter Sep Bank Work).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
exact(Yj1C _ _ _(Yvi bs pl rows n bo arr tx log buf address msg fence first lo
x(dec_clock x)eq_refl(Earlier x Pr On ltac:(lia)))Sep Pending ExLog ExAct).
Qed.
End Boundary.
End QbG4.

Module Qcbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qqx QaSD Qc1Z QaIM Q1H Qj2 QiF QcI0 Qtj QjJ QnJ Q4v Qvg Qas QU QR6 QaK Qa1 Qbj QaE Qsr QbE Qa5 QaQ Qbp Qgf QcO QJ Quf QN Qbh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import QbG4 Qvi.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@YlD HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>Yee x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (Ys1(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YgC0(head:state 64 HostMemory.HostMemory)lower:Prop:=
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->clock b=lower ->YWt head a b ->~YaEe a ->
~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->clock b=lower ->YWt head a b ->RH a ->~Yl4 a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(~YjQ op ->w2n op<>64 ->w2n op<>92 ->~Yav8 a op ->~Yer a op ->List.In(w2n op)YbTw ->
(forall ev,YD a ev ->Ybh a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->~YaSB a op ->~Yer a op ->List.In(w2n op)YbTw ->W b)).

End Residual.

Section Snapshot.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf msg fence first packet address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Earlier:=(YAb start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ye9l(Extra:S->Prop)lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Extra x) /\
((forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Extra x) ->
YcuB start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
YgC0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).

Theorem Yg8H(Extra:S->Prop)lower cell dir floor stop:
(forall x,Extra x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
Ye9l Extra lower ->
YgzK start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros Extract Steps cut Le Prior Past.
destruct(Steps cut Le Prior Past)as(Snap & Next).
split.
- intros x Pr On Time.
pose proof(Snap x Pr On Time)as X.
destruct(Extract x X)as(G & Targets & _ & kb & _ & Key & Layout).
exact(conj X(conj(conj(proj2(proj1(proj2 G)))(proj1 Targets))
(layout_head_cache start x bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout))).
- intros _;destruct(Next Snap)as(Packet & Finish & Dispatch).
refine(conj(Ygyy start head cut bs pl rows n bo arr tx log buf address msg fence first lo _ Packet)(conj Finish _)).
{ intros x Pr On Time;exact(proj1(proj2(proj2(Extract x(Snap x Pr On Time))))). }
intros a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self NoLog.
assert(Off:~(160<=w2n op<=164)).
{ intro Range;apply(NoLog Range).
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Extract x(Snap x Pr On ltac:(lia)))as(_ & _ & Good & _).
exact(proj1(proj1(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Good))). }
destruct(Dispatch a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self)as(Ix & Warm).
split.
+ intros A B C D E I;exact(Ix A B C D E(YcrJ _ I Off)).
+ intros I A B C D E In;exact(Warm I A B C D E(YcrJ _ In Off)).
Qed.
End Snapshot.
End Qcbk.

Module QbG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qqx QaSC Qj2 QiF QjJ QnJ Q4v Qb3U Qcbk Qas QY QT QU Qan QaK Qa1 Qbj QaE Qsr QbE Qa5 QaQ Qa6 Qbp Qgf Qai QcO QJ Quf QN QG Qbh Qeu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@YlD HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>Yee x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (Ys1(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YaMB(codes:list N) (head:state 64 HostMemory.HostMemory)lower:Prop:=
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->clock b=lower ->YWt head a b ->~YaEe a ->
~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->clock b=lower ->YWt head a b ->RH a ->~Yl4 a(w2n op) ->List.In(w2n op)codes ->
(~YjQ op ->w2n op<>64 ->w2n op<>92 ->~Yav8 a op ->~Yer a op ->
(forall ev,YD a ev ->Ybh a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->~YaSB a op ->~Yer a op ->W b)).

End Residual.

Definition Ycfd:list N:=[84;85;93;240;241;242;244;245;250;255].

Theorem YfwC input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=edge ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->edge<clock x ->
YbT x tx /\Yek bs tx msg fence first x) ->
YaMB bs pl rows n bo arr tx log builder msg fence first Ycfd head edge ->
YgC0 bs pl rows n bo arr tx log builder msg fence first head edge.
Proof.
intros D start main builder Sys Path U P Time Floor Order Le Prior Credit Snap(Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem _ _ _ _ _.
assert(Act:w2n op=71 ->Ys1 bs pl rows n bo arr tx log builder msg fence first b).
{ intro Code.
pose proof(YbqD start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & Targets).
unfold w2w in Fetch;rewrite Code in Fetch.
refine(Yg3Q input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Hit U P Time Floor Order _(YmY bs tx msg fence first x a Frame Targets)Funding Read Fetch Run).
apply(Yhg x a tx Fields);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Frame:memory a=memory x). }
split.
- intros A B C E F0[Eq|Rest]Stack;[exact(proj1(Act(eq_sym Eq)))|].
exact(proj1(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest)A B C E F0 Stack).
- intros Ix A B C E F0[Eq|Rest];[exact(proj2(Act(eq_sym Eq)))|].
exact(proj2(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest)Ix A B C E F0).
Qed.
End QbG5.

Module QcuR.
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
Import QaLU QbDc QT QU QeO Qel QaK Qap QaE QaV QhE QQ Qbp QaH QJ Qac Qag Qni QiU QN QEZ Qay QhH.
Import QaFG QaJW.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Yg7q {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yen ev rec addr ->
let Q:=YaJi bs pl rows n bo arr tx log builder msg fence first a in
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Q y /\cellP y ev rec addr(memory a addr)) ->
evaluate(Yz,a)=(None,out) ->Q out /\YD out ev /\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x /\cellP x ev rec addr(memory a addr) ->Q y /\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I & St);split;[exact(YeRn bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z /\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(I & ((E & _) & _) & _ & Same).
exact(conj(YeRn bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz & ((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
destruct(Ynl entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv & Keep).
split.
2:{ split.
- unfold YD;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(YeRn bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YcvA bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+ intros key I;apply Keys;apply in_or_app;now left.
+ intros loc Hi;apply Words;lia.
Qed.
End QcuR.

Module QblN.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import QaFG Qf8 Qbc Qaz Qa9 Qac Qbb Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma Ycxx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
YR bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
Y8J s t bs tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)
H D B Own Before After Keep base off P.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold Yj;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yed s t h r Tr D B).
pose proof(YaX2 s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YA in Cell;unfold YS in Apart;apply Keep;lia.
Qed.

Lemma YbNa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n buf)52 ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Y8J s t bs tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp & old & fresh & warm & H & _).
refine(Ycxx s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
End QblN.

Module QdxV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QGw QciK QbXZ QaWZ Qas QY QT QU Qp7 QaD QQ Qab QJ QfY QaJQ Qie QaG QN QG Qaz QaO.
Import QaFG QaYW QblN Qge.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YlCh {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Y8J s t bs tx msg.
Proof.
intros Ms(prior & (rn & N & _ & D & _ & R & O & _) & _)Before After Slot T K Cases Post.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(YakT s en t bs tx msg
(Ycxx s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YakT en fin t bs tx msg _(YaoB fin t bs tx msg Ft)).
refine(YhjL en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen(Ycd t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)
ltac:(cbn;auto 10)eq_refl Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Yc3Z s t bs tx msg(f_equal fst Same)Dom Byte).
+ destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
refine(YakT s en t bs tx msg
(Ycxx s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YH R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YakT en fin t bs tx msg _(YaoB fin t bs tx msg Ft)).
refine(YhjL en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen(Ycd t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)
ltac:(cbn;auto 10)eq_refl Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QdxV.

Module QdxW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaFG QCE QdxV QbC5 Qas QU QGT Qt5 Qp7 Qij QaD QQ Qh7 Qaf Qao Qbwu QJ QfY QaG QN QG Qaz Qav Qaeo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem YhjT {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->Y8J u t bs tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(YakT u en _ bs tx msg(YaoB u en bs tx msg eq_refl)_).
refine(YakT en z _ bs tx msg _(YaoB z(empty_locals(set_locals(locals u)z))bs tx msg eq_refl)).
refine(YlCh start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycd(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
right;exact(conj Visit Body).
Qed.
End QdxW.

Module QdxX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbL Qbe QaB QaFG QblN QaA QCE QaGd Qa6V QaQ8 QdxW QdP Qas QT QU Qro Qdl Qqa Qp7 QlZ Qij QaD QQ Qa6 Qat Qab QDh Qh7 QJ QfY Qaa QaG QN Qa3 QG Qaz Qby QDy Qad Qae.
Import QxD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem YlCs {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->Y8J e t bs tx msg.
Proof.
intros builder P M0 At(Early & _)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDo e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YbNa e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-Y8J _ ?last _ _ _=>
pose proof(Ycd last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(YakT e t2 last bs tx msg _(YaoB t2 last bs tx msg eq_refl))end.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(YakT e x2 t2 bs tx msg Pair2 _).
exact(YhjT start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(stop:=Yaa h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(Yv0 x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with |-Y8J _ ?last _ _ _=>
pose proof(Ycd last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(YakT e t4 last bs tx msg _(YaoB t4 last bs tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(YakT e x2 t4 bs tx msg Pair2 _).
refine(YakT x2 x5 t4 bs tx msg _ _).
+ pose proof R2 as(_ & (_ & _ & _ & _ & _ & RM2 & _) & _).
pose proof R5 as(_ & (_ & _ & _ & _ & _ & RM5 & _) & _).
refine(Ycxx x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YH RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ exact(YhjT start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QdxX.

Module QcI1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qh9 Qd6 Qbe QaLU Qa1V QGw Qa9B Qxu QPb QaVh QbDc QCE Qaqw QdxX Qbww QaGx Qa9C QaWQ Qas QY QT Qa2 Qy3 Qp7 QZ Qap QFC Qij QaD QaV QhE Qnf QQ Qa6 QEi QeV Qab Qd7 Qh7 QJ Qag Qis QaS5 Qaa QN Qaq QtW Qa3 QG QBl Qk5 Qaz Qby Qad Qae.
Import QaFG QaJW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YhkE {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab) ->
scratchStart<=w2n rec ->(Yls ev rec addr /\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
YaJi bs pl rows n bo arr tx log builder msg fence first h t /\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\YaJi bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ exact(YgCX bs pl rows n bo arr tx log builder msg fence first h x y
(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM0 & _) & _).
pose proof(YaX3 bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(YcvA bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YBk _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ pose proof(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)
as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(proj1 PairX)as(top & _ & _ & _ & Ptr & _).
refine(YcvB bs pl rows n bo arr tx log builder msg fence first h x z PairX
(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YMg x z ev rec addr _ Fr Gap(proj2 Clear)Current
(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YMg x z ev rec addr _ Fr Gap(proj2 Clear)Current
(YIs x z ev rec Fr Gap(YaeK x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
refine(YcvB bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(YakT x en z bs tx msg(YaoB x en bs tx msg eq_refl)_).
exact(YlCs start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcI1.

Module QdxY.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Lemma Yj8T {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YaJi bs pl rows n bo arr tx log builder msg fence first s t ->
memaddrs t=memaddrs s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & P)Dom((_ & (hc & c & _ & Sc & Rc & Wc) &
(ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & O).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).
assert(Move:forall base off h r,YWu bs tx msg base off ->
Yaj s base off(Yv r) ->YaM s h r ->
Yaj t base off(Yv r) /\YaM t hp r).
{ intros base off h r Kind(Addr & Slot)Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(YaX2 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
split;[split;[now rewrite Dom|exact Slot]|exact(conj(proj1(proj1 Group r I))(proj2 Post))]. }
split.
- split;[exact R|];split;[|split].
+ destruct(Move tx 40 hc c ltac:(unfold YWu;auto 6)Sc Rc)as(S & T).
exists hp,c;exact(conj H(conj S(conj T Wc))).
+ destruct(Move tx 8 ha a ltac:(unfold YWu;auto 6)Sa Ra)as(S & T).
exists hp,a;exact(conj H(conj S(conj T Wa))).
+ destruct(Move bs 72 hb b ltac:(unfold YWu;auto 6)Sb Rb)as(S & T).
exists hp,b;exact(conj H(conj S(conj T Wb))).
- destruct(P msg 152 ltac:(unfold YWu;auto 6))as(A & _).
destruct(P msg 160 ltac:(unfold YWu;auto 6))as(B & _).
unfold Yj in A,B;unfold Qaaf.ordered_message_handles,Y8 in *;now rewrite A,B.
Qed.
End QdxY.

Module QdxZ.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Import Qcj QgW QdN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Lemma Yj8W {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
YaJi bs pl rows n bo arr tx log builder msg fence first s t ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(R & P)Keep(RM & (hp & A & B & Sa & Sb & Ta & Tb & Sep) & La & Lb).
destruct(P msg 152 ltac:(unfold YWu;auto 6))as(Ma & Ha).
destruct(P msg 160 ltac:(unfold YWu;auto 6))as(Mb & Hb).
pose proof(Keep 168(or_introl eq_refl))as Ea.
pose proof(Keep 176(or_intror eq_refl))as Eb.
unfold Yj in Ma,Mb,Ea,Eb.
split;[exact R|];split.
2:{ unfold Ybf,Y8 in *;rewrite Ea,Eb,Ma,Mb;auto. }
exists hp;split;[unfold Y8;rewrite Ea;exact A|].
split;[unfold Y8;rewrite Eb;exact B|].
split;[exact Sa|split;[exact Sb|]].
pose proof RM as(_ & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & _).
assert(WordAt:forall spec,List.In spec message_access_rows ->
Yj s msg(record_offset spec)=Word(Y8(memory s)msg(record_offset spec))).
{ intros spec I;destruct(Ybg _ _ _ _ spec W I)as(pre & q & rest & E & ((_ & Slot) & _)).
unfold Yj in *;unfold Y8;now rewrite Slot. }
split.
- apply Ha;[rewrite A,La;exact(WordAt(Build_record_table 152 20 24 4)ltac:(now left))|exact Ta].
- split;[|exact Sep].
apply Hb;[rewrite B,Lb;exact(WordAt(Build_record_table 160 52 56 4)ltac:(right;now left))|exact Tb].
Qed.
End QdxZ.

Module Qdx0.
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
Import QaLU QcuR QCE QcI1 Qas QY QT Qah QR6 Qel QsG QQH QFB QaDp QaBA Qy3 QEK Qp7 QaK QZ Qap QaE Qawa QuH QaD QacC QhE QQ Qbp Qab Qai Qcf Qaf Qc1 QJ Qag Qaa Q6C QN QG Qk5 QaO Qeu.
Import QaFG QaJW.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem YlDD input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
YbT s tx ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
(Yls ev rec addr /\w2n rec<=w2n addr) ->Yen ev rec addr ->cellP s ev rec addr(memory s addr) ->
YaJi bs pl rows n bo arr tx log builder msg fence first s t /\YD t ev /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(Yg7q main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YhkE start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
exact(YcvB bs pl rows n bo arr tx log builder msg fence first s h y
(YaX3 bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.

Theorem YlDz input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YZn s ev rec ->
YbT s tx ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
forall i,i=168 \/i=176 ->
YaJi bs pl rows n bo arr tx log builder msg fence first s t /\YD t ev /\Yj t ev i=Yj s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call slot Where.
set(x:=(ev+n2w slot)%w).
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+slot)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>slot ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Yen ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YlDD input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End Qdx0.

Module QcjY.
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
Import QaLU QcuR QCE QcI1 Qas QY QT Qah QR6 Qel QsG QQH QFB QaDp QaBA Qy3 QEK Qp7 QaK QZ Qap QaE Qawa QuH QaD QacC QhE QQ Qbp Qab Qai Qcf Qaf Qc1 QJ Qag Qaa Q6C QN QG Qk5 QaO Qeu.
Import QaFG QaJW.
Import QnJ QdxY QdxZ Qdx0 QbS8.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem YhkF input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YZn s ev rec ->
YbT s tx ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
Ys1 bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->

Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows
(Ix & child & r & a & b & _ & _ & _ & (St & L))Fetch Call.
pose proof(proj1 Sx)as(E & R & _).
destruct St as(E' & R' & _);unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(YlDz input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call)as Access.
pose proof(proj1(Access 168(or_introl eq_refl)))as Post.
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _).
exact(Yj8T s t bs pl rows n bo arr tx log builder msg fence first Post Dom Ix).
- exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split]]].
+ assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(Yd21 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items
D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Floor Rows Fetch Call)as(_ & _ & _ & _ & Live).
exact Live.
+ exact(Yj8W s t bs pl rows n bo arr tx log builder msg fence first ev a b Post
(fun i I=>proj2(proj2(Access i I)))L).
Qed.
End QcjY.

Module Qb35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qqx QaSC Qj2 QiF QjJ Qb3U Qcbk QU Qa1 Qbj Qsr QbE Qa5 Qgf QcO Quf Qbh.
Import QaDT QnJ Q4v Qb3T QaVi Qas QY QT Qke Qau Qan QaK QaE Qaj Qp1 QQ QaQ Qa6 QbS Qbp Qab Qai QJ Qaa QN QG Qeu.
Import QbQ Qac.
Import QbG5 QcjY QCE Qvg QaD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Definition Ya1X:list N:=[84;85;240;241;242;244;245;250;255].
Lemma YhjN i:List.In i Ycfd ->i<>93 ->List.In i Ya1X.
Proof. unfold Ycfd,Ya1X;cbn[List.In];intros H Ne;assert(93<>i)by congruence;tauto. Qed.

Theorem YfwF input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
lower<=edge ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->edge<clock x ->
YbT x tx /\exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
YaMB bs pl rows n bo arr tx log builder msg fence first Ya1X head edge ->
YaMB bs pl rows n bo arr tx log builder msg fence first Ycfd head edge.
Proof.
intros D start main builder Sys Path U P Time Before After Le Prior Credit Snap(Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhjN _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(YbqD start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qau.Yad guestAst _ s0 D)as Base.
destruct(YUL start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path Hit Time Funding)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Read as(_ & child & r & aa & ak & _ & Low & _ & ((_ & R & _) & _)).
pose proof(proj1(proj1 X))as(_ & Cur & _);rewrite Cur in R;injection R as <-.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields & kb & ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
unfold w2w in Fetch;rewrite Code in Fetch.
assert(Fa:YbT a tx).
{ apply(Yhg x a tx Fields);intros spec J;unfold Yj;now rewrite(f_equal(@memory 64 _)Frame:memory a=memory x). }
pose proof(YhkF input ctxt s0 k sys a b ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys(Yn _ _ _ _ _ _ Path Hit)ltac:(destruct(evaluate(main,sys))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);cbn in Time;lia)
U P After Fr Gap Low(proj1 X)Fa
(YcK x a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Frame Rows)
Read Fetch Run)as(Ix & Warm).
split;intros;assumption.
Qed.
End Qb35.

Module QcuS.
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
Import QaA Qamw QlV QJf QjB QGw Qbdr QNy QaZ7 QbDb QPb Q84 QaAD QaUx QaA7 Qaqw Qas QA6 QgW Qcj QY QT QzQ Qa2 QsA Qcr Qdl FirstDirectRows QxC Qt5 Qy3 QAK QZ Qap Qij QD8 QeP QdN QQ Qa6 Qgr QlT Qbc Qat Qab QhY QaC Qao QJ Qac QbA Qmy QaG QN Qaq Qar Qa3 Qaz Qby QDy QaO Qsz Qa4 Qeu QaT Qav Qae.
Import QxD.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qazm QbJC Qbuj QblN Qbuk QcHZ.
Lemma YdUe {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
Ybx c msg ->YnO origin c bs tx msg ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YnO origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Rx Warm0 Reads Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yv b))in Field.
pose proof Layout as(_ & _ & _ & _ & TF & FM & MF & FH & _).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:Ybx e msg).
{ apply(YqU c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YA in Cptr;lia|exact Warm0]. }
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(pinned_frame origin u2 _ bs tx msg Final).
refine(YgUd origin e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
(YE bs)_ v2 Layout _ Tb2 _ Me T K V Run2 _).
- apply in_or_app;right;rewrite Warm;right;now left.
- apply(YeMj e hp b _ Tb2).
destruct WarmOrder as(A & B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yv b))in B.
rewrite Wb0;lia.
- apply(pinned_frame origin z1 e bs tx msg eq_refl).
exact(Y34 origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1 Rz1
(YbNa c1 z1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order) (proj2 Order)G1 D1 B1 U1 Rc1)
D1(pinned_frame origin c c1 bs tx msg eq_refl Reads)).
Qed.

Lemma YlnM {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybx c msg ->YnO origin c bs tx msg ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
YnO origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Prefix.
refine(YdUe origin c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v M Fr Ev Sk Car Links Order _).
destruct Prefix as(_ & _ & _ & h & o & f & w & Lay & _);exists h,o,f,w;exact Lay.
Qed.
End QcuS.

Module Qdx1.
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
Import QaA Qamw QlV QJf QjB QGw Qbdr QNy QaZ7 QbDb QPb Q84 QaAD QaUx QaA7 Qaqw Qas QA6 QgW Qcj QY QT QzQ Qa2 QsA Qcr Qdl FirstDirectRows QxC Qt5 Qy3 QAK QZ Qap Qij QD8 QeP QdN QQ Qa6 Qgr QlT Qbc Qat Qab QhY QaC Qao QJ Qac QbA Qmy QaG QN Qaq Qar Qa3 Qaz Qby QDy QaO Qsz Qa4 Qeu QaT Qav Qae.
Import QxD.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qazm QcuS QbJC QaJW QblN Qbuj.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YG ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)).
Hypothesis Order:Yah bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.

Local Abbreviation Cx:=(fun x:state 64 F=>YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YldP(origin x y:state 64 F)site f args body ls rt v:
lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YGd f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
Cx x ->Ybx x msg ->
Yak y bs pl rows n bo arr tx log builder msg fence first ->
YnO origin x bs tx msg ->YnO origin y bs tx msg.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Ry Reads.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold YGd in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
exact(YlnM origin c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx(Yh5 x c fl ev a' b' eq_refl Car)L Order
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm
(pinned_frame origin x c bs tx msg eq_refl Reads)Run). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW9 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH c y v(YE bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
destruct(YI8 c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_ & _ & _ & top & o & f' & w & Lay & _);exists top,o,f',w;exact Lay. }
pose proof Rx as(hp & _ & _ & _ & H & _ & Lim & _).
refine(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first Rx Ry _ D Reads).
destruct W as[W|[W|W]].
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;lia.
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;right;lia.
- exact(YbNa x y bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl D B W Rx).
Qed.
End Prelude.
End Qdx1.

Module QbTx.
Import QxD.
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
Import QdV Qbic QgW Qcj QY QT QzQ QU QsA Qdl FirstDirectRows Qt5 QAK Qap QD8 QQ Qa6 Qgr Qat QaC QaO4 QeR QfY Qac QbA QaG QN Qar Qaz Qby QDy QaO Qbm QaT Qav.
Import QaFG QaYW Qbuj Qazm QblN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma YlBs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->Ya s(strlit "k")key ->
evaluate(YdR 24 "k",s)=(None,t) ->Y8J s t bs tx msg.
Proof.
intros G M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row) "k" tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).

assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).

refine(YakT s en t bs tx msg(YaoB s en bs tx msg Entry)_).
refine(YakT en fin t bs tx msg _(YaoB fin t bs tx msg Exit)).
refine(YdHZ en fin bs pl rows n bo arr tx log builder msg fence first row(Yv item)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member ltac:(discriminate)ltac:(discriminate)
SlotE Me T _).
left;exists key,(n2w 1);exact(conj K(conj V Body)).
Qed.
End QbTx.

Module Qc2o.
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
Import Qtj Qazm QaLN Qbzj Qbb Qas QT Qau QbN8 QaOF QNA Qan Qp7 Qaj QaD QQ Qcs Qab Qai QXN QJ QeR Qcm Qaa QN Qaq QG QaRN Qamo QaO Qad.
Import QY QZ QaCo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhc1 origin input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time(Idx & Pins).
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yad _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=YH)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->YA b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,Ydba s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yb9y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log YH a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(Ycrx s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,Ya05 s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }

split.
- exact(YbnU s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P(proj1 Span)D Byte Idx Frame).
- intros off I;rewrite <-(Pins off I);unfold Yj;apply Frame;right;right;left.
unfold YA;destruct I as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc2o.

Module Qc2p.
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
Import Qamw QJf QjB QGw QaLP QhC Qh0 Qan5 QaAn QvN Qtj Q84 QbzJ QaW1 QbzK Qbgn QbeH QbeG QbGP Qpa Q8L Qatz QaBW QaYO QCE Q8u QaWS QbwB QaGd QbeA QahW Qa4i Qb3q Quw QaQ8 Qiw QarH Qas QY QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qan Qp7 Qap Qij QaD Qlj QdN QQ Qa6 Qab Qai QXN QfO Qao QJ Qcn QaO4 QeR Qac Qaa QN Qa3 QG Qaz QaUy Qby QDy Qeu QdZ Qav Qae.
Import Qazm QbJC QblN Qbuj QbTx Qbin Qc2o.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YkwD {F}(origin head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->YnO origin c bs tx msg ->
(forall before last,reached Yfg c Yck before ->Ya before(strlit "addr")addr ->
YbB before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yck,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->YnO origin before bs tx msg ->YnO origin last bs tx msg) ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->YnO origin t bs tx msg.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ya mid(strlit "addr")addr /\Ygi mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\YnO origin mid bs tx msg).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
- split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Key))as Kz.
exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yhx z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
+ pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
+ assert(Post:G mid /\R mid).
{ refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
split;[exact Post|].
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)as Rx.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mid(proj1 Post))as Ry.
refine(Y34 origin x1 mid bs pl rows n bo arr tx log builder msg fence first Rx Ry
(YlBs x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)
Rx Mx(YaS _ _ _)Mark) (proj1(evaluate_invariants _ _ _ _ Mark))_).
apply(pinned_frame origin z1 x1 bs tx msg eq_refl).
exact(Y34 origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(Yhy x1 z1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)
(YbNa c1 z1 bs pl rows n bo arr tx log builder msg fence first BL(proj2 Order)G1 D1 B1 U1 Rc1)
D1(pinned_frame origin c c1 bs tx msg eq_refl Idx)).
}
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(pinned_frame origin last t bs tx msg Close).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin mid last bs tx msg Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(YaJM head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx mid mark bs addr Entry Km)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ last bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:YnO origin marked bs tx msg).
{ exact(YdjR origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked(proj1 W))
(Yhx mid mark bs addr Entry Km)Mk K Write(pinned_frame origin mid mark bs tx msg Entry Im)). }
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yhx mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read);[|exact(pinned_frame origin marked before bs tx msg Next Ik)].
assert(Bound:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.

Theorem YgMX origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ygi c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->YnO origin c bs tx msg ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YkwD origin head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yhc1 origin input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End Ib).
- destruct KeyOrd;lia.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc2p.

Module Qdx2.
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
Import Qh9 Qd6 Qbe QayB QaRQ QJf QjB QaLP Qan5 Qxu QEj QPb QaVh Qtj QCm Q84 QbTf QbGP Qb9 Qpa QaGY QaUx QaKE QaIr Qb3E Qbwx QCE Q8u Qaqw Qa9C QaTb QaS8 QaSw QaS7 Qiw Qas QY QT Qah Qa2 QU QR6 Qjf Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QaV QdN QQ QbZ Qa6 QEi QeV Qv3 Qab Qai Qd7 Qcf Qaf Qc1 Qao QJ QaW Qcn Qag QaS5 Qaa Q6C QmP QN Qa3 QdO QG QBl Qaz Qby Qad QdZ Qae.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qazm QbJC Qc2p.
Theorem Ykwn origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
G h ->R h ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YnO origin x bs tx msg ->YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep Gh Rh At Here En Run Time Reads.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ybw5 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(Ya9N h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(YbQi h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(YaRR x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(YgMX origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Reads)Run Time).
Qed.
End Qdx2.

Module Qdx3.
Import Qcs Qdj Qar QaLN.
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
Import Qh9 Qd6 Qbe QayB QaRQ QJf QjB QaLP Qan5 Qxu QEj QPb QaVh Qtj QCm Q84 QbTf QbGP Qb9 Qpa QaGY QaUx QaKE QaIr Qb3E Qbwx QCE Q8u Qaqw Qa9C QaTb QaS8 QaSw QaS7 Qiw Qas QY QT Qah Qa2 QU QR6 Qjf Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QaV QdN QQ QbZ Qa6 QEi QeV Qv3 Qab Qai Qd7 Qcf Qaf Qc1 Qao QJ QaW Qcn Qag QaS5 Qaa Q6C QmP QN Qa3 QdO QG QBl Qaz Qby Qad QdZ Qae.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QlT QbTg Qeu Qazm QaJW Qbuj QaAn Qdx1 Qdx2 QaJU.
Theorem Ykwr origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->YhM h ev rec ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ybx h msg ->YbT h tx ->
YnO origin h bs tx msg ->YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Warm Fields Reads.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y:state 64 HostMemory=>YnO origin y bs tx msg).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx & Gx & Rx).
assert(Op:Yk5 x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
split;[|exact(conj Gy(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx))].
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head y Gy)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first A B
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y top A B H Dom Byte _))Dom Hx).
intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(YZa(Yh guestFn_op_sload)h Q Move YLG _ M sload_checked r t
(conj Reads(conj Gh Rh))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX & Gx & Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
assert(Gz:G z).
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(hp & _ & _ & _ & H & _ & Lim & _).
refine(Y34 origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z hp A B H Dom Byte _))Dom LiveX).
intros loc L E;apply LowW;exact(N.le_trans _ _ _ E Lim). }
split;[exact Gz|].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbP 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(Yb7W head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(top & _ & _ & _ & H & _).
refine(Y34 origin x z bs pl rows n bo arr tx log builder msg fence first A B
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top A B H Dom Byte _))Dom LiveX).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(YeWW input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep & Rest).
split;[|exact Rest].
exact(Ykwn origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Slot Ptr Cell Key Cache Sep Gh Rh Visit Here En Body ltac:(lia)LiveX).
+ assert(Allowed:YGd f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YcxJ head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct(YgNB h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args
(fun q u L=>All q u(Yac _ _ _ _ L))Cache Warm Fields Visit Here(or_introl Allowed))as(_ & Wx & _ & Cx & _).
exact(YldP h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL origin x z site f args body ls rt v
Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)LiveX).
Qed.
End Qdx3.

Module Qc2q.
Import QaQ5 Q8L Qlj.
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
Import Qh9 Qd6 Qbe QayB QaRQ QJf QjB QaLP Qan5 Qxu QEj QPb QaVh Qtj QCm Q84 QbTf QbGP Qb9 Qpa QaGY QaUx QaKE QaIr Qb3E Qbwx QCE Q8u Qaqw Qa9C QaTb QaS8 QaSw QaS7 Qiw Qas QY QT Qah Qa2 QU QR6 Qjf Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QaV QdN QQ QbZ Qa6 QEi QeV Qv3 Qab Qai Qd7 Qcf Qaf Qc1 Qao QJ QaW Qcn Qag QaS5 Qaa Q6C QmP QN Qa3 QdO QG QBl Qaz Qby Qad QdZ Qae.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import Qazm QbJC QaJW Qbuj Qdx3 QlT Qeu QbTg.
Theorem Yld0 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->(YKG start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygi s bs target ->
Yba start ws ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->YjX pl bs msg cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
Ybx s msg ->YbT s tx ->YI3 s bs tx msg ->YnO s t bs tx msg.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run Warm Fields Reads.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(YjS input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YzO pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=YnO s t bs tx msg).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(Y6d Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Ya9M start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Ybw5 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Ya2J _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YgNC input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Reserve & Ry & Bank).
assert(Wh:Ybx h msg).
{ apply(YqU s h msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Fh:YbT h tx).
{ apply(Yhg s h tx Fields);intros;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
pose proof(Ykwr s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End Wh Fh(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl))))as ReadY.
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
pose proof Ry as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(YcvA bs pl rows n bo arr tx log builder msg fence first y y t
(YaX3 bs pl rows n bo arr tx log builder msg fence first y y RM eq_refl)Dm Byte
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)Words)as(Rt & Peers).
exact(Y34 s y t bs pl rows n bo arr tx log builder msg fence first RM Rt Peers Dm ReadY).
Qed.
End Qc2q.

Module Qc2r.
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
Import QGw QEj Qaf6 Qto QbGJ Qbt9 Qcao Qvg Quw Qas QY QT QR6 Qel Qfq Qan QaK QZ Qap QaE Qhk QhE QdN QQ QlT Qai QJ QN QG Qk5 Qeu QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YldN input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R K Layout Fetch Call i I.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
unfold Yj;set(x:=(ev+n2w i)%w).
pose proof(proj1 Live)as Sx.
pose proof(Ycz s ev rec Sx)as Lo.
pose proof Sx as((Ev & Cur & Empty & Stack) & Bank & Rx).
pose proof Stack as(base & sp & cap & fp & top & B & Sp & Ccap & Size & Limit & Lw & Fitb & Hpt & LowCap & BaseFloor & Ordered & Top).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->j<>i ->x<>(ev+n2w j)%w)
by(intros j J Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:Yls ev rec x)by(split;[right;lia|intros j J;apply Ne;cbn in J;lia]).
assert(Hd:Yen ev rec x)by(split;[intros j J;apply Ne;cbn in J;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite Ccap in Cc;injection Cc as <-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(Ybf5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qc2r.

Module QcI2.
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
Import QaA QGw Qbnm QbJ0 QbGH Qa9F QbaY QaOG QcA QY QU QJB QLb QEb Qp7 QZ QaD QaWM QQ QbW QazE QaG QN Qaq Qar QCw Qatu QaO Qad Qbm Qng QaT QeE Qae.
Import QaFG QhC QbzE Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ye5R {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YEU s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->w2n tx+72<=w2n address ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Yb4 s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->
Y8J s t bs tx msg.
Proof.
intros M(prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _ & _ & Block & Tx & Warm & G & ND & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:forall stop,Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
(forall b len a,owns b len ->YS b len log YH ->YA b len a ->
memory t a=memory s a) ->
(forall q b len a,List.In q active ->Yv q<>Yv outer ->
YV q b len ->YA b len a ->memory t a=memory s a) ->
Y8J s t bs tx msg).
{ intros stop Pt Align Grow Keep Peer.
unfold active in *.
rename G into Group.
set(sp:=Build_record_table 32 20 24 8).
assert(Sp:List.In sp tx_rows)by(unfold sp;cbn[tx_rows List.In];tauto).
destruct(Ybg _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
assert(Id0:Yv outer=Yv item).
{ pose proof(proj2 Slot)as So;pose proof(proj2 Sl)as Sq;change(Yj s tx 32=Word(Yv item))in Sq;congruence. }
intros base off P;split.
- unfold Yj;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Keep bs 80);[left;left;left;auto|left;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r ReadSlot Tr;apply(Yed s t h r Tr D B).
pose proof(YaX2 s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P ReadSlot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Distinct:Yv item<>Yv r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yv(old++pre0))(map Yv rest0)(Yv item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ change(record_offset sp)with 32;destruct P as[(Q & _)|[(_ & [A|A])|(Q & _)]];try rewrite Q in *;lia. }
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yv(old++pre0))(map Yv(rest0++warm))(Yv item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell;refine(Peer r b len a I _ Seg Cell);rewrite Id0;exact(not_eq_sym Distinct). }
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
assert(Width:Yas outer=20).
{ destruct(Ybg _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre & q & post & E & Bind & Size & _).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yv outer=Yv q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yv q))in Sq;congruence).
rewrite(Ya6 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+ destruct(YbuG s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro(YbpU s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply Yrl;auto.
+ destruct(YbuG s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro(YahZ s tx hp log kb outer registry target Live Early)
Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply Yrl;auto.
+ destruct(YdVF s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & Aln & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply Yrl;auto.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya6 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YQX r items).
assert(Group:YcS s hp owns(r::(rest++active))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(Yrl _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yv r<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YaqY s hp kb r Al Tr Earlier)as Q.
destruct(YaOA s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & Aln & Grow & Id & _ & _ & Gt & Keep & Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End QcI2.

Module QcI3.

Import Qcs Qdj.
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
Import Qcab Qctk Qctl Qctm Q8u Qad.
Import QJf QjB Qh0 QbS3 QcGJ QvN Qtj Qpa QaOG QCE QaC7 Qas QT QU Qan Qp7 QaD QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qcn Qac Qaa QN QG QCw QdZ.
Import Qb9 QctW QaAn QcHP Qar Qaq.
Import QaR QbOK Qbgq QaCo QcI2 Qcjb Qan5 Qnl QeR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem Ylh3 origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
account_key_phase true s tx target ->YeJ s bs target ->YnO origin s bs tx msg ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\YnO origin en bs tx msg /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Pins Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YbnT input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:YnO origin after bs tx msg).
{ exact(YcWJ origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase)
(YhW s account bs target Entry Block)Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Pins)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(pinned_frame origin after x bs tx msg E Save)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem YeGF origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->YcL bs target ->YnO origin y bs tx msg ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\YnO origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
assert(Keys:account_key_phase true y tx target /\YeJ y bs target).
{ destruct Position as[Early|Hi].
- exact(YaCh y bs pl rows n bo arr tx log builder msg fence first target
(Ypw y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase & Block).
destruct(Ylh3 origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & Rec & Me & Ge & We & A & K & T & Selected & Update & Frame).
destruct(YcWL head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf & Query).
pose proof(Ye5R en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After Older A K T ltac:(right;destruct Position;[left;lia|now right])Update)as Peers.
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(Y34 origin en fin bs pl rows n bo arr tx log builder msg fence first(RM en Ge) (RM fin Gf)Peers
(proj1(evaluate_invariants _ _ _ _ Update))Rec)).
Qed.
End QcI3.

Module Qdx4.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QJf QjB Qan5 QaAn Qa24 Qtj Q84 QbzJ Qbgn QbeH QbeG Qpa QaYO QCE Q8u Qb3q Qiw QarH Qas QY QT QU Qan Qp7 Qap Qg6 QaD Qlj QdN QQ Qa6 Qab Qai QXN QfO Qao QJ Qcn QeR Qac Qnu Qaa QaG QN Qa3 QG Qaz QaUy Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QaCo Qbin Qc2o.
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem Yku3 origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ygi c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->YnO origin c bs tx msg ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YYe original c c t addr v(reached_root _ _) (proj1 M)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(pinned_frame origin c t bs tx msg Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(YaJM head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx c mark bs addr Entry Key)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(pinned_frame origin done_ t bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:YnO origin marked bs tx msg).
{ exact(YdjR origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked(proj1 W))
(Yhx c mark bs addr Entry Key)Mk K Write(pinned_frame origin c mark bs tx msg Entry Idx)). }
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(YcD c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yhx c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcD marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(Yhc1 origin input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End(pinned_frame origin marked before bs tx msg Next Ik)).
apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qdx4.

Module QcI4.
Import QaQ5.
Import Qcs Qdj Qar QaLN.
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
Import Qamw QJf QjB QGw QaLP QhC Qh0 Qan5 QaAn QvN Qtj Q84 QbzJ QaW1 QbzK Qbgn QbeH QbeG QbGP Qpa Q8L Qatz QaBW QaYO QCE Q8u QaWS QbwB QaGd QbeA QahW Qa4i Qb3q Quw QaQ8 Qiw QarH Qas QY QT QzQ QU Qbd Qdl FirstDirectRows Qt5 Qan Qp7 Qap Qij QaD Qlj QdN QQ Qa6 Qab Qai QXN QfO Qao QJ Qcn QaO4 QeR Qac Qaa QN Qa3 QG Qaz QaUy Qby QDy Qeu QdZ Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QaCo Qdx4 Qc2p.
Theorem YfbB origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(YnO origin x bs tx msg ->YnO origin t bs tx msg).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YasT head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ybjf input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(Yku3 origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Ix)Run Time).
Qed.
Theorem Yfbw origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
Ygi x bs target ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YnO origin x bs tx msg ->(G t /\R t) /\YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YasT head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YTV h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0 & _ & _ & _ & _ & _ & Lim0 & BT0 & TF0 & FM0 & MF0 & FH0 & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ybjf input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low
(Yhx u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Gz & Rz).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YbNd input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(Yhx u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof(Yhx x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Yb7T input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yhx z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YzO pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time). }
{
exact(YgMX origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(Yhx z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(pinned_frame origin x c bs tx msg eq_refl Ix)Run Time). }
Qed.
End QcI4.

Module Qdx5.
Import QaQ5.
Import Qcs Qdj.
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
Import Qbid QJf QjB QGw QcaL QhC QbDh QbDi Qh0 Qan5 QEj QaAn QvN Qtj Q84 QaW1 QbzK Qbgn Qb9 Qpa Qa63 QbzL QbYe Q8L Qatz QaBW QaBX QaFS QaCn QaGe QaBG QCE Q8u Qvg QbzI Quw Qiw Qas QY QT Qah QsA QR6 Qfq Qce QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QaE QuH Qij QaD Qhk QacC QaV QBT QdN QQ Qa6 Qab Qai Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ Qae.
Import Qao Qbez QaLP QaCo QaJW QblN QcI4 QcuS QbOW QcHR QbTa Qnl QPb QaG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem Yln3 origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(Yb4 h bs tx msg fence first target \/YcL bs target) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->

G h ->R h items ->
let Live:=fun u=>G u /\YnO origin u bs tx msg /\YYk h u bs pl rows n bo arr tx log builder msg fence first in
YnO origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->YJ site(strlit "set_storage")args ->
Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t /\YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp & _ & _ & _ & _ & _ & gtop & gbt & gtf & gfm & gmf & gfh & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Done:Live t);[|exact(conj(proj1 Done)(proj1(proj2 Done)))].
refine(Yapj h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(fun _ _ RX=>RX)))Run Good Time).
- intros x y Mx Op(Gx & Ix & Pre).
pose proof(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
refine(conj Gy(conj _(YcvC h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre))).
destruct Op as(_ & Dm & B & W).
pose proof(RM x Gx)as(hp & _ & _ & _ & H & _ & Lim & _).
refine(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy)
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx & Ix & Pre)En Body Bound.
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- exact(Ydt9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y34 origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top & _ & _ & _ & H & _ & Cap & _).
destruct Eff as[S|[W|W]].
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- refine(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YbNa x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
refine(YbL1 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(YcAj head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_ & Rx).
destruct(proj2(YaQL head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YdUe origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML Order(RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(Yblv head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya1 x e bs tx msg fence first eq_refl X Pre)).
+ destruct(Ybw4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx & Step).
destruct(YfbB origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz & _) & Keep). refine(conj Gz(conj(Keep Ix)_)).
intros _;exact(YeA h x z bs tx msg fence first(Pre Rx)Step).
+ pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Ygi x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YkJ x bs tx msg fence first target(Yb2 h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))
as(hq & item & Pq & Sq & Rq & Wq & Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Yb2W x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(Yfbw origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz & _) & Iz).
refine(conj Gz(conj Iz _)).
intros _;refine(YeA h x z bs tx msg fence first(Pre(RM x Gx))_).
destruct Position as[Created|Pos].
* exact(proj2(Ydpd input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Body Bound Index)).
* exact(proj2(Ye4g input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YbgU h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2(proj1(proj2(proj1 Ih))))Pos)Cache Sep PW Placed Loc Pos Gh Rh At Here En Body Bound Index)).
+ exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix Pre))En Body Bound).
Qed.
End Qdx5.

Module QcI5.
Import Qcs Qdj.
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
Import QaA QGw QhC QbDh QbzE Qbnm QbJ0 QaAn Qtj Qb9 Qcau QVU Qpa Qa9F QaOG QCE Quw QaC7 Qas QcA QY QT QU QJB QLb QEb Qan Qp7 QZ Qcu QaD QaWM QQ QbZ Qab Qai QJ QeR Qac QbW Qaa QazE QaG QN Qaq Qar QG QCw Qatu QaO Qad Qbm Qng QaT QeE QdZ Qae.
Import QcI2 Qbio QaCo Qcum.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YieB origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yb4 s bs tx msg fence first target ->YbS s bs tx ->YnO origin s bs tx msg ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(YDZ s ->YDZ en) /\(Yb1 s en bs tx msg fence first /\YnO origin en bs tx msg) /\mapped en /\G en /\R en /\Ya en(strlit "addr")target /\
Ya en(strlit "key")kb /\Ya en(strlit "outer")address /\
YEU en tx prior log kb address lo items hp outer registry count /\
evaluate(Yqn,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(Y9k s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcK x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya1 s account bs tx msg fence first Entry)as Pre.
destruct(YkJ account bs tx msg fence first target
(Yb2 s account bs tx msg fence first target Pre Created)
(YdD s account bs tx Entry Ix))as(Phase & Block).
destruct(Yb86 input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga & Ra).
assert(Save:Yb1 s after bs tx msg fence first).
{ apply(YeA s account after bs tx msg fence first(Ya1 s account bs tx msg fence first Entry)).
exact(YaKe input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Rec:YnO origin after bs tx msg).
{ exact(Ye0A origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
U P Read ltac:(lia)ltac:(lia)target Phase Block Arg
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Marks)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YahU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[refine(conj _(pinned_frame origin after x bs tx msg E Rec));exact(YeA s after x bs tx msg fence first Save(Ya1 after x bs tx msg fence first E))|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.

Theorem YekI origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->YbS y bs tx ->Yb4 y bs tx msg fence first target ->YnO origin y bs tx msg ->
Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\YnO origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
destruct(YieB origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)
as(en & fin & hp & outer & registry & count & _ & (Save & Rec) & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof Selected as(_ & _ & _ & (_ & Slot & _ & _ & Ptr & _ & _ & _ & (Ro & _) & _) & _).
pose proof(Yajc en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer
(Yb2 y en bs tx msg fence first target Save Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl
(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof(Ye0D head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
pose proof(Ye5R en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After Older A K T(or_introl(Yb2 y en bs tx msg fence first target Save Position))Update)as Peers.
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame
(Y34 origin en fin bs pl rows n bo arr tx log builder msg fence first(RM en Ge) (RM fin Gf)Peers
(proj1(evaluate_invariants _ _ _ _ Update))Rec)).
Qed.
End QcI5.

Module Qdx6.
Import Qcs Qdj.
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
Import Qbid QJf QjB QGw QcaL QhC QbDh QbDi Qh0 Qan5 QEj QaAn QvN Qtj Q84 QaW1 QbzK Qbgn Qb9 Qpa Qa63 QbzL QbYe Q8L Qatz QaBW QaBX QaFS QaCn QaGe QaBG QCE Q8u Qvg QbzI Quw Qiw Qas QY QT Qah QsA QR6 Qfq Qce QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QaE QuH Qij QaD Qhk QacC QaV QBT QdN QQ Qa6 Qab Qai Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ Qae.
Import QaG QcI3 Qct9 QbOW Qnl Qdx5 QaCo QcI5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YlhK origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YqB ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
(Yb4 h bs tx msg fence first target \/YcL bs target) ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
YfO h tx ->
G h ->R h items ->
YnO origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t /\YnO origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Yln3 origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx & Pins & Pre)En Body Bound.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YTt h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ya3m input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_ & Rows & _) & _);exact Rows.
- destruct(YcWM input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_ & Rows & _);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCn y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdD x y bs tx eq_refl Ix)as Iy.
assert(Result:G z /\YnO origin z bs tx msg /\
(Yak z bs pl rows n bo arr tx log builder msg fence first ->Yb1 y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(Ydpm input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YekI origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy
(Yb2 h y bs tx msg fence first target(YeA h x y bs tx msg fence first(Pre(RM x Gx)) (Ya1 x y bs tx msg fence first eq_refl))Position)
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YeGF origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz & Iz).
exact(conj Gz(conj Iz(YdWD input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz & Iz & Post).
refine(conj Gz(conj Iz _)).
intro Rt;refine(YeA h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeA x y z bs tx msg fence first(Ya1 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qdx6.

Module Qdx7.
Import Qlj Qcs Qdj.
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
Import Qbid QJf QjB QGw QcaL QhC QbDh QbDi Qh0 Qan5 QEj QvN Qtj Q84 QaW1 QbzK Qbgn Qb9 Qpa Qa63 QbzL QbYe Q8L Qatz QaBW QaBX QaFS QaCn QaGe QaBG QCE Q8u Qvg QbzI Quw Qiw Qas QY QT Qah QsA QR6 Qfq Qce QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QaE QuH Qij QaD Qhk QacC QaV QBT QdN QQ Qa6 Qab Qai Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ Qae.
Import Qazm QeD Qdx6 Qc1S QaCo QaAn.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YlhP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first s ev ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n tx+72<=w2n address ->YfO s tx ->w2n msg+176<=lo ->YI3 s bs tx msg ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YnO s t bs tx msg /\YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as <-.
destruct Layout as(ws & cache & items & Work & PW & Placed & Location & Prefix & Sep & Rows).
pose proof Loc as(pm0 & addr0 & P0 & C0 & K0 & L0).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))
as(cm & target & Ptr & Cell & Safe & Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Yg7p 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap
(Ycz s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:YfO h tx)by(exact(proj2(Ygl s h tx msg Eq)Marks)).
assert(Mode:Yb4 h bs tx msg fence first target \/Qnl.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yb2 s h bs tx msg fence first target(Ya1 s h bs tx msg fence first Eq)Created). }
pose proof(YlhK s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF
(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep Mode PW(YnS s h ws bs Eq Placed)Location Hm
HereG
(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End)as(Gy & Pins).
exact(conj(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h y Gy)Pins).
Qed.
End Qdx7.

Module Qc2s.
Import Qlj.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qqx QaDT QiF Qtj QCm QbGB Qas QT Qan QuV QaK QaE QaD Qpb QQ QaQ Qai QcO QJ Qaa QN QG Qaz QdZ.
Import QbXV Qvg Qr3 Qhk QyH Q6C QR6 Qi7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.



Import Qafz QnJ QbTv Q84 Q4v Qc2q Qc2r QbYk QaAn Qcj QY QbA.
Import QEj Qcf Qdx7 QcaR QcaS QbTh QbGI QaH3 QeD QZ Qap.
Theorem Yg9t input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low Older Above Packet KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(Yub s ev Buf Arena(Ready ev E))as(H32 & _ & _ & Al & _).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(YPm s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
pose proof(proj1(proj2 Target))as Marks.
assert(Align:YhM s ev rec)by exact(conj(proj1 X)(ex_intro _ _(conj H32 Al))).
destruct(YlhP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above Reads Key Layout Fetch Call)
as((Post & Pins) & _).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YJz ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\Ya0 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(YcrD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))
ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(YcjP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))
ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).
refine(YcxP t ev rec bs pl rows n bo arr tx log builder msg fence first
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt)))Post Fr Lo Gap Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj.
assert(Diff:(ev+n2w i)%w<>(rec+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Off,R32 in Eq by lia;lia).
destruct Position as[Pos|Pos].
- refine(proj2(Ybuc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache(ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I)ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
- refine(proj2(YcjQ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache(ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call
(Safe i I)ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
}
unfold Ybf,Y8;unfold Yj in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)),
(Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qc2s.

Module Qc2t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qqx QaDT QiF Qtj QCm QbGB Qas QT Qan QuV QaK QaE QaD Qpb QQ QaQ Qai QcO QJ Qaa QN QG Qaz QdZ.
Import QbXV Qvg Qr3 Qhk QyH Q6C QR6 Qi7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.



Import Qafz QnJ QbTv Q84 Q4v Qc2q Qc2r QbYk QaAn Qcj QY QbA.
Theorem Yg74 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(Yub s ev Buf Arena(Ready ev E))as(H32 & _ & _ & Al & _).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
pose proof(proj1(proj2 Before))as(Warm & Fields).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(YPm s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
destruct(Yld0 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key(or_introl Slot)Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call Warm Fields Reads)as(Post & Pins).
destruct(YcxI input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key(or_introl Slot)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt & Stack & _).
refine(YcxP t ev rec bs pl rows n bo arr tx log builder msg fence first
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt)))Post Fr Lo Gap Stack _).
pose proof(YldN input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Layout Fetch Call)as Cells.
unfold Ybf,Y8;unfold Yj in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)),
(Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qc2t.

Module QcuT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qqx QaSC Qj2 QiF QjJ Qb3U Qcbk QU Qa1 Qbj Qsr QbE Qa5 Qgf QcO Quf Qbh.
Import QaDT QnJ Q4v Qb3T QaVi Qas QY QT Qke Qau Qan QaK QaE Qaj Qp1 QQ QaQ Qa6 QbS Qbp Qab Qai QJ Qaa QN QG Qeu.
Import QbQ Qac.
Import QbG5 QcjY QCE Qvg QaD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Import Q8y Qpa Qb35 Qc2t Qtj Qvg Q4v Q9R QaAn QaDT Qpb Qan QdZ Qaz QR6.
Definition YbTB:list N:=[85;240;241;242;244;245;250;255].
Lemma sload_partition i:List.In i Ya1X ->i<>84 ->List.In i YbTB.
Proof. unfold Ya1X,YbTB;cbn[List.In];intros H Ne;assert(84<>i)by congruence;tauto. Qed.

Theorem YfwD input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->
lower<=edge ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->edge<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
YaMB bs pl rows n bo arr tx log builder msg fence first YbTB head edge ->
YaMB bs pl rows n bo arr tx log builder msg fence first Ya1X head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low KeyGap Le Prior Credit Snap(Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)84)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(sload_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(YbqD start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qau.Yad guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(YoT bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)Yd2=Some(ValWord kb))by(now rewrite(f_equal(@globals 64 _)Frame:globals a=globals x)).
destruct(Yg74 input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low KeyGap Early Fetch Run
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (YmY bs tx msg fence first x a Frame Targets)
(YiR start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End QcuT.

Module QcjZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qqx QaSC Qj2 QiF QjJ Qb3U Qcbk QU Qa1 Qbj Qsr QbE Qa5 Qgf QcO Quf Qbh.
Import QaDT QnJ Q4v Qb3T QaVi Qas QY QT Qke Qau Qan QaK QaE Qaj Qp1 QQ QaQ Qa6 QbS Qbp Qab Qai QJ Qaa QN QG Qeu.
Import QbQ Qac.
Import QbG5 QcjY QCE Qvg QaD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Import Q8y Qpa Qb35 Qc2s QcuT Qtj Qvg Q4v Q9R QaAn QaDT Qpb Qan QdZ Qaz QR6.
Definition YbB3:list N:=[240;241;242;244;245;250;255].
Lemma Yhdw i:List.In i YbTB ->i<>85 ->List.In i YbB3.
Proof. unfold YbTB,YbB3;cbn[List.In];intros H Ne;assert(85<>i)by congruence;tauto. Qed.

Theorem YfwE input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n pl+64<=w2n bs ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YE bs)+64<=w2n log ->
lower<=edge ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->edge<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
YaMB bs pl rows n bo arr tx log builder msg fence first YbB3 head edge ->
YaMB bs pl rows n bo arr tx log builder msg fence first YbTB head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low Older Above Packet KeyGap Le Prior Credit Snap(Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)85)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(Yhdw _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(YbqD start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qau.Yad guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & _ & _ & Frame & _ & _ & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(YoT bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)Yd2=Some(ValWord kb))by(now rewrite(f_equal(@globals 64 _)Frame:globals a=globals x)).
destruct(Yg9t input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low Older Above Packet KeyGap Early Fetch Run
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)
Ka ltac:(lia) (YmY bs tx msg fence first x a Frame Targets)
(YiR start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix & Warm).
split;intros;assumption.
Qed.
End QcjZ.

Module Qb36.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx Qc1W QaSC QaIM Q1H QiF QaSB Qtj QbG5 Q4v Qpa Qvg Q8y QcjZ QdA Qas QT Qau QR6 Qan Qbj Qaj QaD Qpb QbE Qa5 QQ QaQ Qbp Qai QJ QN QG QdZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Definition YaiB:list N:=[240;241;242;244;245;250].
Lemma YfPp i:List.In i YbB3 ->i<>255 ->List.In i YaiB.
Proof. unfold YbB3,YaiB;cbn[List.In];intros H Ne;assert(255<>i)by congruence;tauto. Qed.

Theorem YfwA input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n pl+64<=w2n bs ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->lo=w2n packet+96 ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall y,QbE.driver_prefix head y ->Yal Yap y=true ->edge<=clock y ->YbL start y) ->
lower<=edge ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->edge<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\Yfj x bs pl rows n bo arr tx log buf address msg fence first lo /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
YaMB bs pl rows n bo arr tx log builder msg fence first YaiB head edge ->
YaMB bs pl rows n bo arr tx log builder msg fence first YbB3 head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low L0 FP FB Bank Le Prior Credit Snap(Clean & Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)255)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YfPp _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(YbqD start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qau.Yad guestAst _ s0 D)as Base.
destruct Origin as(x & y & Pr & On & Step & Next & Frame & Exit & Tick & Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx & Targets & Logs & kb & Early & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(YoT bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame
(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
destruct(Bank y(QbE.prefix_next head x y Pr On Step)Next ltac:(lia))
as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)as Ga.
destruct(YfPj cell dir floor packet stop input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Hit Time Funding ltac:(lia)Fetch Run After Before J(proj1(proj2 Ga))
(YmY bs tx msg fence first x a Frame Targets)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Logs)
(YiR start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
L0 PL O BA Low SP Nib FP FB Ga(ex_intro _ ev(ex_intro _ rec(YpM y b ev rec Exit St))))as(Ix & Warm).
split;intros;assumption.
Qed.
End Qb36.

Module Qdx8.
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
Import Q6O QK1 QDE QY QT QU Qxo Qyr QZ Qf7 QQ QbS Qt3 QbA QeX QjA QnQ Qae.
Open Scope N_scope.

Theorem Yhwp {F}(entry finish:state 64 F)root stack ev rec tail bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped entry ->
YtC entry ev rec tail ->Ycn entry bs tx msg fence first((ev,rec)::tail) ->
Ya entry(strlit "t")(Y8(memory entry)ev 136) ->
Ya entry(strlit "key")key ->FLOOKUP(locals entry)(strlit "value")=Some(Val val) ->
evaluate(Yh guestFn_htab_set,entry)=(Some(panSem.Return v),finish) ->
Ycn finish bs tx msg fence first((ev,rec)::tail) /\YtC finish ev rec tail.
Proof.
intros N Me(Pk & Tf' & Sep)Cq Tl K V Set_.
pose proof Pk as(tab & keys & nodes & ord & cap & size & stride & Q136 & Re & Order & _).
pose proof(Yk7l entry ev tail tab keys nodes ord cap size stride Sep Q136 Re)as Sp'.
assert(T:Ya entry(strlit "t")tab).
{ unfold Y8 in Tl;change(memory entry(ev+n2w 136)%w)with(Yj entry ev 136)in Tl;rewrite Q136 in Tl;exact Tl. }
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp & Hp & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(YaqO entry finish tab keys nodes ord key x cap size stride val v Re Me T K V Set_);
[change(w2n Yy)with scratchStart;lia|unfold YEm,Ysv;repeat split;right;lia]. }
split;[|split;[|split]].
- destruct Cq as(owns & Rt & Res).
destruct(YhwN entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key val v Rt Fe Q136 Re Order
(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' & Act).
eexists;split;[exact Rt'|].
intros q r'[E|I]b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(Ylf _ _ _ _ _ N q r' I)as(Above & Fq).
pose proof(Yev entry q r'(Tf' q r' I))as(tq & ok & on & oo & oc & sz & st & Pq & _ & Oq & _ & Rq104 & _).
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fq as(_ & Rq & _);change scratchEnd with 2965299200 in Rq.
assert(Rs:Yef entry q b len).
{ apply(YAS entry finish q tq b len Pq).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite Yq by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O & A);split;[left;exact O|exact A].
- exact(Yf2n entry finish ev rec key val v Pk Me Fe Tl K V Set_).
- exact(YhwM entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- intros addr st A S H.
unfold Yj in A;rewrite Keep in A by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj in Q136;rewrite Q136 in A;injection A as <-.
destruct(Ya3G entry finish tab keys nodes ord key cap size stride val v Re Me T K V Set_)as(Rf & _).
destruct(YeXm finish tab keys nodes ord cap size stride Rf)as(S8 & Sb).
rewrite S8 in S;injection S as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
subst st.
exact(YhwL entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v N Tf' Re Order Me T K V Sp' Set_).
Qed.
End Qdx8.

Module QbPc.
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
Import SourceSemantics Parameters.
Import Qdx8 QY QT QU Qxo Qyr Qp2 Qb8 QZ QbF Qap QaE Qp1 QsK QQ QbS Qbp QbA QN Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
 
Lemma YiFm {F}(s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->(w2n addr+8<=w2n rec+104 \/w2n ev<=w2n addr) ->memory t addr=memory s addr) ->
Yaw s ev rec ->Yaw t ev rec.
Proof.
intros(Lo & Roof & _)Gap Gk Mem((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YD;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybd in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold YD in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold YD;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in *.
change(YWP(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
Theorem Yip6 {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first key val v:
nested_frames root stack((ev,rec)::tail) ->mapped s ->
rj_inv o ev rec tail l bs tx msg fence first s ->
Ya s(strlit "t")(Y8(memory s)ev 136) ->
Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val val) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return v),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N M((Ex & Pk & Place & L) & C & Obs)Tl K V Run.
destruct(Yhwp s t root stack ev rec tail bs tx msg fence first key val v N M Pk C Tl K V Run)as(Ct & Pt).
pose proof(proj1 Pk)as(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & Rec & _).
assert(T:Ya s(strlit "t")tab).
{ unfold Y8 in Tl;change(memory s(ev+n2w 136)%w)with(Yj s ev 136)in Tl;rewrite Pub in Tl;exact Tl. }
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.

assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Ex))as(ev' & rec' & A & B & _ & H & _).
pose proof(proj1(proj2(proj1 Ex)))as Cur;rewrite Cur in B;injection B as <-;exact H. }
assert(Keep:forall p,w2n rec<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory s p).
{ intros p High Band;apply(YaqO s t tab ok on oo key p oc size stride val v R M T K V Run).
- change(w2n Yy)with scratchStart;lia.
- destruct Order as(Floor & O & N1 & Kt & Tab);unfold YEm,Ysv;lia. }
assert(Hi:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split;[exact Ct|]].
- split;[exact(YiFm s t ev rec Fr Gap(YUD s t _(proj1 M)Run)Keep Ex)|].
split;[exact Pt|split;[intros base cap;rewrite !Hi by lia;exact(Place base cap)|now rewrite Hi by lia]].
- intros p H;rewrite <-(Obs p H);apply Keep.
all: destruct H as([(i & Small & ->)|Above] & _);[rewrite Yq by(pose proof(w2n_lt ev);lia);lia|lia].
Qed.
End QbPc.

Module QaNX.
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
Import QaEg QbPc QHw QdP QY QT Qce QaE Qp1 QBT QQ Qh3 QbS Qab Qbq Qao QJ QbA QN Qa3 QcZ Qhz Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YfNR {F}(o h x t:state 64 F)root stack ev rec tail l bs tx msg fence first site args body ls rt ret:
mapped h ->YD h ev ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M Ev N J At Here(vs & Args & Look & Tick)Run.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj2(proj1 J))))as(tab & ok & on & oo & oc & size & stride & Slot & _).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
refine(Yip6 y t o root stack ev rec tail l bs tx msg fence first key(Word val)ret N Mu
(YSt o x y root stack ev rec tail l bs tx msg fence first N eq_refl eq_refl eq_refl J)_ K V Run).
unfold Y8;change(memory y(ev+n2w 136)%w)with(Yj x ev 136);rewrite Slot;exact T.
Qed.
End QaNX.

Module Qdx9.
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
Import QjY QaEg QaLV QHw QaKg QayS Qax4 QauF Qa8v QaA9 QaFF QeD QGm QaJi Qvg Quw Qas QY QT Qa2 Qan QaK QZ Qf7 QaE QbQ QaV QQ Qa6 QbS Qab Qai Qao QJ Qac QbA Qaa QN Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yisx input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yab h ev ->Yab t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(YcOj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(Ybmm input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ybjh input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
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
End Qdx9.

Module QaNY.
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

Import QBE QT QU Qke QeO QaK QbQ QaV Qatx Qp1 QQ QbS Qbp QaH QJ Qac QiU QN QEZ Qatl Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfO8 {F} main(start a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w 255)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->
(forall h y r,reached main start(Yh(Yt8 255))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 255),h)=(r,y) ->Yaf r ->
rj_inv h ev rec tail l bs tx msg fence first y /\Yab y ev) ->
evaluate(Yz,a)=(None,out) ->
rj_inv a ev rec tail l bs tx msg fence first out /\Yab out ev.
Proof.
intros Site Fetch M N Body Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z /\Yab z ev).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y).
{ intros x y SF(I & B);split;[exact(Yi0 x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yab(Yl y)ev);rewrite SF;exact B. }
set(en_d:=YaY a(n2w 255)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 255)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start(Yh(Yt8 255))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 255),h)=(r,y) ->Yaf r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X & C & Obs) & Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en_d z 255 _ _ ret(YSC 255(or_intror(or_introl eq_refl)))(YSB 255(or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en_d z 255 _ _ exn(YSC 255(or_intror(or_introl eq_refl)))(YSB 255(or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz a)as(kk & W).
destruct(YgY a out _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & HH & _)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu & Cu & Ou) & Bu).
assert(Mu:mapped u)by exact(YP _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YcKW a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yg9 u out exn(proj1 Mu)Er Handler)as(err & ls & z' & v & -> & Arg & Exc & End).
pose proof Xu as(((Evu & Curu & Emu & _) & _ & _) & _).
change(Yab(Yl out)ev);rewrite End.
exact(Ycmi(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End QaNY.

Module QaNZ.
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

Import Qd6 Qbe Qh1 QHw Qiw QHj QT Qke QZ QbV QaV QTs QLv Qp1 Qqw QZq QQ QbZ QWY QbS Qab Q3J Qd7 Qao QJ Qac Qag Qj6 Qis QN Qatl Qa3 Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YfO9 {F}(h t o:state 64 F)root stack ev rec tail l bs tx msg fence first r lower:
mapped h ->nested_frames root stack((ev,rec)::tail) ->
(forall site f args x body ls rt v z,List.In f YLi ->lreach opcode h site x ->YJ site f args ->
rj_inv o ev rec tail l bs tx msg fence first x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first z) ->
rj_inv o ev rec tail l bs tx msg fence first h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Write J Run Good Time.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(YSt o x y root stack ev rec tail l bs tx msg fence first N E D B)).
refine(YEG opcode h Q YO2 YDh M(fun x y _=>Transfer x y)_ _ destruct_checked r t J Run _).
- intros q Check x r0 z At Ix Body Flow.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
apply orb_true_iff in Check as[Check|Sq].
+ assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r0(YcV _ _ _ _(proj1 M)At)Body)as Eq.
exact(Transfer x z Eq D Bt Ix).
+ destruct q;try discriminate Sq.
refine(YkSH x z o root stack ev rec tail l bs tx msg fence first _ _ _ _ N Ix Body Flow).
unfold YuS in *;destruct(frame_offset _)as[off|]eqn:E in Sq;[rewrite E|discriminate Sq].
apply andb_true_iff in Sq as[One Two];apply andb_true_iff;split;[apply orb_true_iff;right;exact One|exact Two].
- intros site f args Check Here x p ls rt r0 z L Ix Enter Body Fl.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YDh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct Enter as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x))z r0(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _);exact(Transfer x z Eq D Bt Ix).
+ assert(K:YcE f=true \/f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund").
{ apply Ymf in Gas;destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left|left|left|right;right|right;left];vm_compute;reflexivity. }
destruct K as[Se|[->| ->]].
* destruct Ix as(Lx & Cx & Ox).
destruct(YaKc opcode h root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz & Cz).
destruct(YjI opcode h o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_ & Oz).
exact(conj Lz(conj Cz Oz)).
* exact(Ye8P opcode h o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ YabE M N charge_lookup
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw YaF8 site args Here x p ls rt r0 z At Ix Enter Body Fl).
* exact(Ye8P opcode h o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N YamB
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw YbE8 site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Mask;subst f.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
pose proof Enter as(vs & A & Lookup & _).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as Eb;subst p.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1(proj1(proj1 Ix)))).
pose proof(Ybhc(set_locals ls(dec_clock x))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev _(proj1 Mx)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(Yi0 x(set_locals ls(dec_clock x))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YbeX(set_locals ls(dec_clock x))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros addr[X|[X|(j & Offset & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in Offset;intuition lia);cbn in Offset;intuition lia])Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
exact Iz.
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YaqR f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet Enter Body Fl)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here Enter)as Into.
pose proof(Ya4 _ _ _ _ _ _ _ _ Into Run Body)as Bound.
exact(Write site f args x p ls rt v z W L Here Ix Enter Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End QaNZ.

Module Qdya.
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
Import QbP Qa2 Qax QTI QFC QdK Qcu QbO QQ QfC Qf1 QhJ QJ QaS Qcm QNg QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import ListNotations.
Definition YgJj:=Ya35++map strlit
["u256_is_zero";"acct_is_empty";"u256_lt";"u256_sub";"acct_copy";"u256_add";"htab_item";"htab_del";"jdel";"destroy_storage";"jset";"set_account";"destroy_account";"modify_state_commit"].
Definition YklV:=Eval vm_compute in fold_left Yp4 YgJj Yaq9.
Definition YgJi(p:prog 64):=
arena_check YklV p &&
forallb(fun k=>call_global_check k(enabled(YEu k))p)
(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) &&
YjK[]p &&YhO p &&excludes_site YlV Yl9 p.

Lemma YeUX f : List.In f(map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
match FLOOKUP Yi f with Some(_, (p,_))=>YgJi p |None=>false end=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.

Theorem Ykl1 {F}(x z:state 64 F)f args body ls rt v sp:
mapped x ->
List.In f(map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yll sp(globals x) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall low,YaG low(globals x) ->YaG low(globals z)).
Proof.
intros M Name(vs & A & L & _)Run Sp.
pose proof(YeUX f Name)as Check.
unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP Yi f)as[[params[b sh]]|];[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold YgJi in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((((C & G) & H) & W) & E).
set(y:=set_locals ls(dec_clock x))in *.
split.
- intros key In.
destruct(in_app_or(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) [strlit "scratch_ptr"]key In)as[I|[<-|[]]].
+ rewrite forallb_forall in G.
exact(YbD _ _(@Yms F _)_(G key I)y z _(proj1 M)Run).
+ pose proof(YoB Yp4(@YtB(Yll sp)F) (@YCI(Yll sp)(YSw sp)F)YgJj Yaq9(YaVj sp))as Env.
transitivity(Some(ValWord sp));[exact(Yp8 _(YSw sp)_ Env _ C y z _ M Sp Run Logic.I)|symmetry;exact Sp].
- intros low Init;exact(Yhk _ y z low v(proj1 M)H W E Init Run).
Qed.
End Qdya.

Module QaYX.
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
Import Qi7 QhC QJ3 QaJW QeD QaAE QAs Qa5B QT QU Qan Qhk QbZ Qai QJ Qag Qaa Qbf QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgNe input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->
w2n YF<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yrk s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u /\Yrk s u bs tx msg fence first).
refine(proj2(YKR input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj(proj1 I) (Yu6 s s bs tx msg fence first eq_refl))_ _ _ _ Call)).
- intros u w Frame(L & Read).
exact(conj(proj1(YaX3 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(Ypv s u w _ _ _ _ _ Read(Yu6 u w _ _ _ _ _ Frame))).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live & Read)F.
pose proof(YHi u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post(Ypv s u w _ _ _ _ _ Read(Yxg u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad(L & Read)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Yh2 s en bs pl rows n bo arr tx log builder msg fence first I
(f_equal(@Yx _)Fr)(f_equal(@memaddrs 64 _)Fr)(f_equal(@be 64 _)Fr))as(_ & Cache & Ix).
assert(Step:Yrk en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+ assert(Mode:YdQ en bs tx key).
{ destruct Key as[Low|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix))Low)|now left]. }
destruct(YfL en bs tx key Ix Mode)as(Tx & Bl).
exact(YbKW input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L).
+ destruct(YkJ en bs tx msg fence first key
(Yb2 s en _ _ _ _ _ _(fun X V=>proj1(Yu6 s en bs tx msg fence first Fr X V))Created)
Ix)as(Tx & Bl).
exact(Yczb input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L). }
exact(conj(proj1(Step _ L)) (Ypv s en last _ _ _ _ _ Read Step)).
Qed.
End QaYX.

Module QaMm.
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
Import Qi7 QjY QaCM Qbgo QE0 QaZ8 QbwF QaYX QbjL QJ3 QbwQ QeD Qbig QbwH QAs QbwI Qb9 Qiw QT QU QwI Qau Qan QaK QZ Qaj Qnl Qhk QQ QbZ Qa6 QbS Qn5 Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma YitA input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached main start Yz o ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n rec<=w2n p ->scratchStart<=w2n p /\w2n rec<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YQ3 q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N & ((Exec & Packet & Bank & Slot) & _) & _)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(Yy5 boot o lower M(Yad _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
pose proof Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(YaJ _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e & r & _ & R & _ & Lo & _).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as <-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YbFC input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Definition YdrW:=List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem YitC input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f YdrW ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n rec<=w2n p ->memory z p=memory x p /\Yrk x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(YaJ _ _ _(proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YitA input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaOa y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
split;[exact(Keep addr High)|].
exact(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)
(YbA2 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)).
- destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfL y bs tx _(proj2(proj2 Ty))Mode)as(Tx & Bl).
split.
2:{ exact(Ypv x y z _ _ _ _ _(Yu6 x y _ _ _ _ _ eq_refl)
(Ybnq input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))). }
exact(YaVW y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Y8K input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(Yh2 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
split.
2:{ exact(Ypv x c z _ _ _ _ _(Yu6 x c _ _ _ _ _ eq_refl)
(YgNe input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D(Yn _ _ _ _ _ _ Visit Into)U P Tc eq_refl
(YgF x c bs tx msg fence first key(Ya1 x c bs tx msg fence first eq_refl)Key)
Floor Call Bound)). }
exact(YbwY input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key
(YgF x c bs tx msg fence first key(Ya1 x c bs tx msg fence first eq_refl)Key)
eq_refl High Safe Call).
- destruct(YaJK input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End QaMm.

Module Qdyb.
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
Import QAs QL4 QY QZ Qap Qf7 QFC Qp1 QbS Qbp Qjz QaS QeX QjA QN Qaq QMF QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YkGi {F}(en z o:state 64 F)root stack ev rec tail l bs tx msg fence first(sp:word 64):
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
memaddrs z=memaddrs en ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals en)k) ->
(forall low,YaG low(globals en) ->YaG low(globals z)) ->
w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory z a=memory en a) ->
Yrk en z bs tx msg fence first ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox)Dom Gk Grow SpRec High Step.
destruct(Step owns Rt)as(ROz & Keep).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YA b len a ->memory z a=memory en a)
by(intros b len a Ob Mb Cw;exact(Keep b len Ob Mb a Cw)).
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YG p /\w2n sp<=w2n r /\YAO en p r).
{ intros p r[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(Yev en ev rec Act))).
- destruct(Ylf _ _ _ _ _ N p r I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(Yev en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yj en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite T in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & E);lia. }
destruct(YPz en ev rec tail Px)as(hp & Hp).
split.
- apply(YcF9 en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ exact Grow.
+ intros a A;destruct(YxU en ev rec hp a(Yev en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* destruct(YIC en ev rec hp a(Yev en ev rec Act)Fe Hp A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists owns;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:Yj en p 136=panSem.Word tab)by(unfold Yj in *;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YAS en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob & Mb);exact(conj Ob Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite Yq by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qdyb.

Module QaN0.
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
Import QjY Qdya QaMm QeD Qdyb QT Qan QaK Qp1 QQ Qa6 Qab Qai Qao QJ Qac QN QdY Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YfPr input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->

forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f YdrW ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
rj_inv o ev rec tail l bs tx msg fence first x ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound J.
pose proof(YitC input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound)as Keep.
destruct(proj1(proj2(proj1(proj1 J))))as(base & cap & sp & _ & _ & Sp & Le & _).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Hit)(Yac _ _ _ _ At))as Mx.
destruct(Ykl1 x z f args body ls rt v sp Mx Name En Call Sp)as(Keys & Grow).
exact(YkGi x z o root stack ev rec tail l bs tx msg fence first rec
(proj1 Bo)J(proj1(evaluate_invariants _ _ _ _ Call))Keys Grow(N.le_refl _)
(fun p H=>proj1(Keep p H))(proj2(Keep rec(N.le_refl _)))).
Qed.
End QaN0.

Module Qdyc.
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
Import QjY QaNX Qdx9 QaNY QaNZ QaN0 QaMm QauF QeD QGm Qvg Quw Qas QT Qke Qan QaK QaE QbQ Qp1 QQ Qa6 Qab Qai Qao QJ QaW Qac QN Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YisD input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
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
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Emit t Call.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(YfO8 main start s t root stack ev rec tail l bs tx msg fence first Site Fetch
(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaN _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(Yisx input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log h y r Hit Eq Run Flow Low _).
change(Yab(Yl h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YfO9 h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _
(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YfPr input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal
h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4: exact(Q ltac:(cbn[QaMm.YdrW map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YfNR s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X & C & Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
End Qdyc.

Module Qdyd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbOb QaCL Qlb QlG QY QT Qah QaEB QbaV Qax Qce QZ Qap Qf7 QaE QR8 QQ QxN QqM Qab Qf1 QfB Qaf Qao QJ QaS QN QaiR QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Local Opaque evaluate Yi guestAst.

Theorem YizW input ctxt s0 k en t ev rec hp rv(P:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YG ev ->YD en ev ->
Yo en hp ->w2n hp<=w2n Yy ->Ycp en ev rec ->
(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
P(ev+n2w 88)%w ->Yiy en ev P ->
(forall a,YdW en ev a ->P a \/scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
Ycp t ev rec /\forall a,P a ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Range P88 Layout Owned Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Ybef en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
split;[|intros;rewrite Mem;reflexivity].
apply(YmX en t ev rec Pk(Yzc en t Me(YP _ _ _ _ Run Me))).
+ intros low L;unfold YaG in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QaEB.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(Ym0 emitter en(w2n hp)(proj1 Me)NoReset Ya19 Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QaEB.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QaEB.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Here:YJ ProofBatch0082.QaEB.log_site(strlit "log_append")ProofBatch0082.QaEB.log_args)by(split;reflexivity).
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YaNE input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).

assert(Px:Yiy x ev P).
{ pose proof Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold YfF,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydi x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(Ydi x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QaEB.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p)
by(intros p I;specialize(Range p I);lia).
destruct(YaMg(set_locals ls(dec_clock x))z ev entry h v P Mx Fr Ptr
(proj2 Bound)Band P88 Px Name Log Ex)as(_ & K).
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
assert(Whole:forall a,P a ->memory t a=memory en a).
{ intros a A;destruct(Range a A)as[Lo|High].
- refine(YXr input ctxt s0 k en t ev hp rv a D M Enter Fr Ev H Hi Lo _ Run).
destruct Layout as(ld & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & Sep).
exists ld,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
intros p[->| ->];apply Sep;assumption.
- rewrite Mem,K by exact A;exact(Keep a High). }
split;[|exact Whole].
assert(Active:Ycp x ev rec).
{ apply(YmX en x ev rec Pk(Yzc en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;destruct(Owned a A)as[I|High];[|exact(Keep a High)].
pose proof(Whole a I)as W;rewrite Mem,K in W by exact I;exact W. }
pose proof(Ydxa(set_locals ls(dec_clock x))z ev rec entry h v Active Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.

apply(YmX z t ev rec Pz(Yzc z t(YP _ _ _ _ Ex Mx)(YP _ _ _ _ Run Me))).
+ intros low L;unfold YaG in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.
End Qdyd.

Module QaN1.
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
Import Base Classical.
Import QaFT Qdyd QL4 QY QT Qa2 QBm Qfq QZ Qf7 Qp1 Q1w Q8s QQ QbS QxN QqM Qab QJ QaS QeX QjA QaR QN QG QMF Qad QnQ Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YfSO input ctxt s0 k s t o root stack ev rec tail l bs tx msg fence first rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)s ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
(forall hp owns,YZ s bs tx msg fence first owns ->Yo s hp ->
YcfG s s ev hp bs tx msg owns tail) ->
evaluate(Yh guestFn_emit_transfer_log,s)=(Some(panSem.Return rv),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros D start Map Enter N((Sx & Px & Plx & L88) & (owns & Ren & Res) & Obs)Slots Run.
pose proof(path_mapped _ _ _ _ Map Enter)as M.
pose proof Ren as(cursor & _ & _ & _ & Hc & Ac & Lim & _).
pose proof(Slots cursor owns Ren Hc)as Apart.
pose proof Px as Pen.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(Ycz s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act & Tl & Asep).
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
change(w2n Yy)with scratchStart in Lim.
pose proof(Yb0v s cursor bs tx msg fence first owns ev rec tail Ren Hc Pen)as Below.
set(P:=YeaJ s s ev rec tab cursor bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off & O & ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y28 s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:Yiy s ev P)by exact(Yfqr s s ev rec tail cursor bs tx msg fence first owns tab Fe Rlo Ren Hc Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yy)in Lim.
assert(Owned:forall a,YdW s ev a ->P a \/scratchStart<=w2n a).
{ intros a[(tb & T & Del)|(ld & L & i & I & ->)].
- rewrite P136 in T;injection T as <-;left;left;exact Del.
- destruct Own as(ld' & data & n & cap & Slot & Vec & Low & Gap' & _).
rewrite L in Slot;injection Slot as <-;right;rewrite Yq by(pose proof(w2n_lt ev);cbn in I;lia);lia. }
destruct(YizW input ctxt s0 k s t ev rec cursor rv P D Map Enter Fe
(proj1(proj1 Sx))Hc Lim Act Band P88 Hbig Owned Run)as(Final & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall name,List.In name YbTT ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ assert(Ok:forallb(fun key=>call_global_check key(preserves_key key 12)(Yh guestFn_emit_transfer_log))YbTT=true)
by(vm_compute;reflexivity).
rewrite forallb_forall in Ok;intros name I;exact(YbD _ _(Ybw name 12)_(Ok name I)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
destruct(Y9r s t _ cursor rv(or_introl eq_refl)M Hc Ac Lim Run)as(stop & Hst & Ast & Lo1 & Hi1).
assert(Grow:forall low,YaG low(globals s) ->YaG low(globals t)).
{ intros low(h & Hh & L1 & U1);exists stop;split;[exact Hst|unfold Yo in Hc;rewrite Hc in Hh;injection Hh as <-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,Yj s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as <-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(Yev s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _ & Oq & _ & Rq & _).
rewrite T in Q136;injection Q136 as <-.
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roofq & _);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[split;[|split;[split;[|split]|split]]|].
- apply(YcPP s t ev rec Fe Gap);[intros key I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact Final.
- intros pp q I;apply(YmX s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(Ylf _ _ _ _ _ N pp q I)as(Above & Frq).
destruct(YPz s ev rec tail Px)as(hps & Hps).
pose proof(Yev s pp q(Tl pp q I))as(tq0 & ok0 & on0 & oo0 & oc0 & sz0 & st0 & Q0 & _ & Oq0 & _ & Rq0 & _).
pose proof Oq0 as(Q01 & Q02 & Q03 & Q04 & Q05).
pose proof Hps as Hq;unfold Yo in Hq,Hc;rewrite Hc in Hq;injection Hq as <-.
destruct(YxU s pp q cursor a(Yev s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+ destruct(YIC s pp q cursor a(Yev s pp q(Tl pp q I))Frq Hps A X)as(b & len & Rs & Cw).
apply Keep;right;right;left;right;exists pp,q,b,len;exact(conj I(conj Rs Cw)).
+ apply Kev;lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:Yj s ev 136=panSem.Word tb)by(unfold Yj in *;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as <-.
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I0;unfold Yj;apply Keep;left;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YaTZ s t tab sd a Hdr).
assert(T8:Yj s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(Yev s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136 & Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(YAS s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold Yj in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold Yj in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split.
+ refine(YfBr s t cursor stop bs tx msg fence first((ev,rec)::tail)owns Ren Res
(YccB s ev rec tail Act Tl)Hc Hst Ast(conj Lo1 Hi1)_ _ Dom Be _ Kfive).
* apply Kg;cbn;tauto.
* apply Kg;cbn;tauto.
* intros a A;apply Keep;right;right;left;left;exact A.
+ intros a H;rewrite <-(Obs a H);destruct H as([A|A] & _);[apply Keep;right;left;exact A|apply Kev;lia].
Qed.
End QaN1.

Module QaN2.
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
Import QbeE Quj QAs QGm QZ Qp1 Q1w QbS Qt3 QeX QaR QN Qad QnQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Lemma YfSQ {F}(s x:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->YtC s ev rec tail ->
rj_inv s ev rec tail l bs tx msg fence first x ->
Yjs s bs tx msg fence first ev ->YSa s ev tail ->
Yrk s x bs tx msg fence first ->Yadw s x ev ->
forall hp owns,YZ x bs tx msg fence first owns ->Yo x hp ->
YcfG x x ev hp bs tx msg owns tail.
Proof.
intros N(_ & Tl & _) ((_ & Px & _ & L) & _ & Obs)Res Apart Step(Pub & Words)hp owns Rt H.
assert(Rx:Yjs x bs tx msg fence first ev).
{ intros q data cap Slot Data Cap Small Low.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
destruct(Res q data cap Slot Data Cap Small Low)as(G & own & T & O).
exact(conj G(ex_intro _ own(conj(proj1(Step own T))O))). }
assert(Ax:YSa x ev tail).
{ intros q data cap Slot Data Cap Small Low p r base len I Seg.
rewrite Pub in Slot;rewrite(Words q Slot 0 ltac:(cbn;auto))in Data;rewrite(Words q Slot 16 ltac:(cbn;auto))in Cap.
apply(Apart q data cap Slot Data Cap Small Low p r base len I).
destruct(Ylf _ _ _ _ _ N p r I)as(High & Fr).
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(Tl p r I)as(tab & ok & on & oo & oc & size & stride & T & _ & (O1 & O2 & O3 & O4 & O5) & _ & B & _).
assert(Keep:forall a,w2n ev+280<=w2n a ->memory x a=memory s a).
{ intros a A;apply Obs;split;[now right|intro E;rewrite E in A;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia]. }
refine(YAS s x p tab base len T _ _ Seg).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
pose proof Rt as(h & _ & _ & _ & Top & _ & Limit & _).
unfold Yo in Top;pose proof H as Hp;unfold Yo in Hp;rewrite Hp in Top;injection Top as <-.
destruct(YaoN x ev rec tail l bs tx msg fence first hp owns Px L Rx Ax Rt H Limit)
as(d & n & c & _ & _ & (Data & _ & Cap) & Pos & _ & _ & _ & End & Clear).
pose proof(proj1 Px)as Act.
intros l0 data count cap Slot(D & _ & C)Fit Low.
rewrite L in Slot;injection Slot as <-.
rewrite Data in D;injection D as <-.
rewrite Cap in C;injection C as Eq.
assert(Small:cap<dimword 64 /\c<dimword 64)by(pose proof(w2n_lt l);lia).
rewrite !N.mod_small in Eq by lia;subst cap.
split.
- destruct Act as(tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Cl).
destruct(proj2(Cl l d c L Data Cap(proj2 Small))Low(c-1)ltac:(lia))as((cursor & _ & Bound & Bounded) & _).
change(w2n cursor<=scratchStart)in Bounded;lia.
- intros a A;exact(proj2(Clear a A)).
Qed.
End QaN2.

Module Qdye.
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
Import QjY Qdyc QayS QaE7 QaN1 QaN2 Qax4 QauF Quj QaA9 QeD QAs QGm Qvg Quw Qiw Qas QT Qke Qan QaK QbQ Qaj Qp1 QQ Qa6 Qab Qai QJ Qaa QN Qa3 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YisC input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
Yab s ev ->
YSa s ev tail ->
forall t,evaluate(Yz,s)=(None,t) ->
rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf Apart t Call.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
pose proof(proj1 B)as N.
refine(YisD input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.
pose proof(YdPz input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b site args lower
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
End Qdye.

Module Qdyf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qqx Qdye Qaht Qc1W QbpG Quj QaIM Q1H QiF QbG4 Qpx Qtj Q4v Qpa Qb3V QblB Qvg Q8y QdA Qas QT Qau QR6 Qan QaK Qdi Qa1 Qbj Qca Qak QaE Qaj Qc6 QuH QaD Qpb QbE Qa5 QQ QaQ Qcy Qab Qai QaH Qor QJ Qaa QN QG Qay Qaz QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import Ast.
Import ListNotations.

Lemma Yitj input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Yek bs tx msg fence first x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yb2Y(dec_clock x) ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 255)) ->
Head y /\YbL start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Ye7U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(Yad guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(YlC _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(YmY bs tx msg fence first x en eq_refl Targets)as Ready.

pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)as Good.
pose proof(proj1(proj2 Ge))as Orders.
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
pose proof Je as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
set(builder:=BuilderKeyBuffer buf).
assert(B:Yb6 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en)
by exact(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))).
assert(Apart:YSa en ev tail).
{ intros q data cap Q Data Cap Small LowD p r b len I Seg;apply NNPP;intro Bad.
apply Clear;exists ev,rec,tail;split;[exact Cs|].
exists q,data,cap,p,r,b,len;exact(conj Q(conj Data(conj Cap(conj Small(conj LowD(conj I(conj Seg Bad))))))). }
pose proof(proj1 Ready ev E)as Loc.
pose proof(proj1(proj2 Ready))as Marks.
destruct(YisC input ctxt s0 k main sys en start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Sys U P(path_mapped _ _ _ _ M Sys)Here Fetch B Loc Order ltac:(lia)TimeSys Len Orders Marks
(proj1(proj1 Good)ev E)Buf Apart u Call)as(Post & PlacedU).
split;[exact(conj Post PlacedU)|split].
- refine(YfPj cell dir floor packet stop input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path FromHead TimeSys _ ltac:(lia)Fetch Call After Before Je Orders Ready Good Len
L0 PL O BA Low SP Nib FP FB Ge(ex_intro _ ev(ex_intro _ rec(proj1(proj1(proj1 Post)))))).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- right;intros items Rows.
pose proof(YcOk en bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys u lower root stack ev rec tail l aa ak D Sys Here U P TimeSys ltac:(lia)Before After Orders Marks Good Len
B Loc Order Fetch Call)as Advance.
destruct(Y5n en bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Len Good E)
as(ws & item & initial & Placed & (Gap0 & Safe) & Live0 & Prefix).
destruct(YafV en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial items Live0 Rows)
as(kept & Common & Sub).
exists kept;split;[|intros q I;exact(proj2(Sub q I))].
refine(proj1(Advance ws item kept Placed(conj _(fun parent A q I=>Safe parent A q(proj1(Sub q I))))Common Prefix)).
intros b len d width I Sg;refine(Gap0 b len d width _ Sg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r & Ir & Sg2)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg2).
Qed.
End Qdyf.

Module QcI6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qqx QiF Qpx QnJ Q4v Qbue Qb3T Qb3V Qb3U QbJW Qvg Q8y QdA Qas QY QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE QbQ Qaj Qc6 QuH QaD QbE Qa5 QQ QaQ Qcy Qab Qai QaH Qor QJ Qac Qaa QN QG Qay Qeu.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import Ast.
Import ListNotations.

Lemma YkKP input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
YbT x tx ->Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 71)) ->
Head y /\YbL start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Read Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Ix0 & W0 & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yd7e input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.

pose proof(YmY bs tx msg fence first x en eq_refl Read)as Ren.
destruct(proj1 Ren ev E)as(cm & target & Msg & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fen:YbT en tx).
{ apply(Yhg x en tx Fields);intros;reflexivity. }
split.
{ refine(Yc9F main sys en u root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)
Here Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h z r0 SiteH Eq Run Good.
destruct(YfT en en h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eq
(conj N(conj J(conj(conj(proj1(proj1(proj1 J)))L)Ix))))as(_ & (X & R0 & _) & (_ & Lh) & Ih).
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
assert(Fh:YbT h tx).
{ apply(Yhg en h tx Fen);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory en). }
destruct(proj1(YmY bs tx msg fence first en h Eq Ren)ev(proj1(proj1(proj1 X))))
as(ch & tgt & PtrH & TgtH & Kh & Ph).
assert(Lh0:w2n ch+40<=scratchStart \/w2n ev+280<=w2n(ch+n2w 32)%w).
{ destruct Ph as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
destruct(YgUc input ctxt s0 k sys h z r0 lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ch tgt
D Sys SiteH U P TimeSys Floor Order N Lh0 PtrH TgtH Fh Kh
(conj Bh(conj(conj X(conj R0(fun _ _=>eq_refl)))(conj Ih(ex_intro _ aa(ex_intro _ ak Lh)))))Run Good)as(By & Jy & _).
exact(conj Jy By). }
split.
{ assert(Reach:reached driver head Yz en).
{ refine(YlC _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w G Pos Tick)). }
refine(Yg3Q input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Reach U P TimeSys Floor Order Fen Ren _ _ Fetch Call).
- exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
- exact(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0)). }
right;intros items Rows.
destruct(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)
as(ws & item & _ & Work & _ & _ & _ & Prefix & _).
exact(proj2(YdPI input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items ws item kb
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt TK Fen Lo J Ix L Work Prefix Rows Fetch Call)).
Qed.
End QcI6.

Module Qcbl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx Q1H QiF QhR QbG4 Qpx QbG5 Q4v QcI6 Qvg QdA QT Qan QaK Qdi Qa1 Qbj Qca Qak QaD QbE Qa5 QaQ Qcy Qbp Qai QaH QcO QJ QN Qkf QG Qay Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yfk start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YhOf(codes:list N) (s t:S)j:Prop:=
YbM s t j \/
(~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\~Ytl s b /\
(List.In(w2n b)codes \/160<=w2n b<=164 /\Yb2Y s)).

Definition YbbS(codes:list N):Prop:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut ->
Yln x ->Head(dec_clock x) ->YbL start x ->
source_work YI YU(dec_clock x)=Some j ->
YhOf codes(dec_clock x)y j ->Head y /\YbL start y.

Theorem YfwI input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
YbT x tx /\Yek bs tx msg fence first x /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
YbbS Ycfd ->YcuB start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Rest] & _)]|(NC & pc & b & Pc & Fetch & NE & NS & Bad)].
- apply Step;now left.
- pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields & Targets & kb & Layout).
unfold w2w in Fetch;rewrite <-Byte in Fetch.
rewrite Eq in *.
exact(YkKP input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Targets Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl Rest))))) ].
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Boundary.
End Qcbl.

Module Qcj0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx Qdyf Qb36 Q1H QiF QhR QbG4 Qpx Qtj Q4v Qvg QcjZ Qcbl QdA QT QR6 Qan QaK Qdi Qa1 Qbj Qca Qak QaD QbE Qa5 QaQ Qcy Qbp Qai QaH QcO QJ QN Qkf QG Qay Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yfk start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yhv9(codes:list N) (s t:S)j:Prop:=
YbM s t j \/
(~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\~Ytl s b /\
(List.In(w2n b)codes \/(160<=w2n b<=164 \/w2n b=255) /\Yb2Y s)).

Definition Ydgs(codes:list N):Prop:=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut ->
Yln x ->Head(dec_clock x) ->YbL start x ->
source_work YI YU(dec_clock x)=Some j ->
Yhv9 codes(dec_clock x)y j ->Head y /\YbL start y.

End Boundary.

Theorem YfwH start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
Yek bs tx msg fence first x /\Yfj x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
Ydgs start head cut bs pl rows n bo arr tx log buf address msg fence first lo YaiB ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo YbB3.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After L0 FP FB Le Prior Credit Snap PL Other.
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|[Range Conflict]])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)255)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YfPp _ Byte No))))))]. }
destruct(classic(Yb2Y(dec_clock x)))as[Bad|Clear].
{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_intror Code)Bad))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx & Targets & Pack & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(Yitj input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop
D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear L0 FP FB Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror(conj(or_introl Range)Conflict))))))].
Qed.
End Qcj0.

Module QbYx.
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
Import QcH Qf3 Qbpy QaZ5 QGm Q8L QoU QeX QaR Qar Qad.
Open Scope N_scope.
Import ListNotations.

Import QaRc Qave Qbnw Qcc QjA Qaq.

Lemma YcAi(p r top:word 64)tail:
List.In(p,r)tail ->exists child,List.In(child,p)(saved_pairs top tail).
Proof.
revert top;induction tail as[|(q,u)rest IH];intros top I;[contradiction|].
destruct I as[E|I].
- injection E as <- <-;exists top;now left.
- destruct(IH u I)as(child & J);exists child;now right.
Qed.

 
Lemma YfBo(s:state 64 HostMemory.HostMemory)ev rec tail bs pl tx msg fence first ws item:
YaK s ev rec tail ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YaA s ws item ->YjX pl bs msg item ->
~Y8s s ev msg ->Yw0 s msg ->
forall p r,List.In(p,r)((ev,rec)::tail) ->Yat(Yef s p)item.
Proof.
intros C(owned & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & Own)Cache Loc Active Clear p r I.
assert(No:~Y8s s p msg).
{ destruct I as[E|J].
- injection E as <- <-;exact Active.
- destruct(YcAi p r rec tail J)as(child & Edge).
intro Bad;apply(Clear child p);[exists ev,rec,tail;auto|now left]. }
intros b len c k Sel Seg.
pose proof(proj2(Own p r I b len Sel))as Above.
destruct(Loc c k Seg)as[(_ & End)|High];[right;lia|].
apply NNPP;intro Bad;apply No;exists ws,item,b,len,c,k;split;[exact Cache|split;[now left|auto]].
Qed.
End QbYx.

Module QbgB.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qma QY QAB QbA Qax2 Qgw Qia QoU QcW QZ Qa1 Qbj Qcc QaE QbE Qa5 Qji QbS Qcy Qkv Qt3 Qac Qlg Qbh Qjp QnQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition saved_mark(s:S)r:Prop:=
Yj s r 16=panSem.Word(n2w 0) \/
w2n(Y8(memory s)r 48)<=w2n(Y8(memory s)r 8).

Definition saved_marks(s:S)(fs:list(word 64*word 64)):Prop:=
forall p r,List.In(p,r)fs -> saved_mark s r.

Lemma YjLM root stack fs:
nested_frames root stack fs -> forall p r,List.In(p,r)fs ->w2n r+104<=dimword 64.
Proof.
intros N;induction N;intros p r[Eq|I].
- injection Eq as <- <-;pose proof(w2n_lt ev);lia.
- contradiction.
- injection Eq as <- <-;pose proof(w2n_lt child);lia.
- exact(IHN p r I).
Qed.

Lemma YdHn(s t:S)ev rec tail root stack:
nested_frames root stack((ev,rec)::tail) ->YdV s t ev rec ->
saved_marks s((ev,rec)::tail) ->saved_marks t((ev,rec)::tail).
Proof.
intros N Obs Old p r I.
pose proof(YaJ _ _ _ N)as((_ & Gap & _) & _).
assert(Band:Ybxc ev rec r).
{ destruct I as[Eq|I];[injection Eq as <- <-;now left|].
right;split;[exact(proj1(Ylf _ _ _ _ _ N p r I))|].
exact(YjLM _ _ _ N p r(or_intror I)). }
assert(K:forall i,i<64 ->i<>32 ->memory t(r+n2w i)%w=memory s(r+n2w i)%w).
{ intros i B D;exact(Obs _(Y2L ev rec r i Gap Band B D)). }
unfold saved_mark,Yj,Y8;rewrite !K by lia;exact(Old p r I).
Qed.

Lemma Yg0O(s:S)r parent prev kind m:
saved_mark s r ->Yiq s r parent prev kind m ->kind<>n2w 0 ->
w2n(Y8(memory s)r 48)<=w2n prev.
Proof.
intros[Bad|Bound] (_ & V & K & _)NZ.
- rewrite K in Bad;injection Bad as Eq;contradiction.
- change(w2n(Y8(memory s)r 48)<=w2n(theWord(Yj s r 8)))in Bound.
rewrite V in Bound;exact Bound.
Qed.
End QbgB.

Module QaGf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYx QbG4 Q4v QbGT Qave QoU Qcc QeX QN Qad.
Import QbgB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Fixpoint packets_ordered(s:S)(frames:list(word 64*word 64)):Prop:=
match frames with
| []=>True
| (ev,_)::tail => packets_ordered s tail /\
forall b len,YcJ s ev b len ->
forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n b
end.

Definition Yq6(s:S):Prop:=forall ev rec tail,YaK s ev rec tail ->
packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail).

Lemma YjTZ s:Yq6 s ->~Yb2Y s.
Proof.
intros O(ev & rec & tail & Chain & l & data & cap & p & r & b & len & Slot & D & C & Small & Low & I & Rel & Bad).
apply Bad;right;refine(proj2(proj1(O ev rec tail Chain))data(8*cap)_ p r I b len(or_introl Rel)).
right;exists l,cap;auto 6.
Qed.

Lemma YdKJ s t frames:
packets_ordered s frames ->
(forall p r,List.In(p,r)frames ->forall b len,YcJ t p b len ->YcJ s p b len) ->
packets_ordered t frames.
Proof.
induction frames as[|[ev rec]tail IH];[auto|].
intros(Old & Before)Back;split.
- apply IH;[exact Old|intros p r I;exact(Back p r(or_intror I))].
- intros b len A p r I a n B.
exact(Before b len(Back ev rec(or_introl eq_refl)b len A)p r I a n(Back p r(or_intror I)a n B)).
Qed.

Definition YeO9(s:S)(tail:list(word 64*word 64))(hp:word 64):Prop:=
forall p r,List.In(p,r)tail ->forall a n,YcJ s p a n ->w2n a+n<=w2n hp.

Lemma YeP1 s ev rec tail bs tx msg fence first hp:
YaK s ev rec tail ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
YeO9 s tail hp.
Proof.
intros Chain Target C Ptr p prev I a n Item.
destruct(YcAi p prev rec tail I)as(ch & J).
assert(Edge:YwV s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycn s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns & Rt & All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as <- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(YaQ8 s bs tx msg fence first p prev[]Single LogP)as RX.
destruct RX as(h & _ & _ & _ & Top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
unfold Yo in Ptr,Top;rewrite Ptr in Top;injection Top as <-.
exact(proj2(proj2(Bound a n Item))).
Qed.

Lemma Ygu4 s t ev rec tail hp:
packets_ordered s((ev,rec)::tail) ->YeO9 s tail hp ->
(forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len) ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->
packets_ordered t((ev,rec)::tail).
Proof.
intros(Older & Before)Below Back Advance;split;[exact(YdKJ s t tail Older Back)|].
intros b len Alloc p r I a n Other.
specialize(Back p r I a n Other).
destruct(Advance b len Alloc)as[Old|New];[exact(Before b len Old p r I a n Back)|exact(N.le_trans _ _ _(Below p r I a n Back)New)].
Qed.
End QaGf.

Module Qbul.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qma QaGf Qax2 Qgw Qia QoU QcW QZ Qa1 Qbj Qcc QaE QbE Qa5 Qji QbS Qcy Qkv Qt3 Qac Qlg Qbh Qjp QnQ.
Import QbgB.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjT5(s t:S)ev rec tail root stack child fresh kind msg:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC s ev rec tail ->Yq6 s ->
YD t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
saved_mark t fresh ->kind<>n2w 0 ->Yiq t fresh ev rec kind msg ->YdV s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len) ->
(forall b len,~YcJ t child b len) ->Yq6 t.
Proof.
intros C N(_ & Full & _)Old Et Ct Mark NZ Link Obs Parent Empty e top rest(E & R & Chain).
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as <-.
split.
2:{ intros p r[Pair|I].
- injection Pair as <- <-;exact Mark.
- exact(YdHn s t ev rec tail root stack N Obs(proj2(Old ev rec tail C))p r I). }
split;[|intros b len A;exfalso;exact(Empty b len A)].
apply(YdKJ s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
- injection Pair as <- <-;exact Parent.
- destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(YZX s t ev p r High Fr Above(Full p r I)).
Qed.

Lemma YjUb head n:Yys 1 head=Some n ->Yq6(YcY head).
Proof.
intros Meter ev top tail(A & B & Ch).
destruct(YaRO head n Meter)as(e & r & E & R & Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as <-;rewrite R in B;injection B as <-.
pose proof(Ylb _ e r _ Ch _(spill_root(YcY head)e r Tag))as Eq.
injection Eq as ->;split.
2:{ intros p q[Pair|I];[injection Pair as <- <-;now left|contradiction]. }
split;[exact I|intros b len A0 p prev[]].
Qed.

Definition Ygu1 head(cut:N) (Valid:S->Prop):Prop:=
forall a b,QbE.driver_prefix head a ->Yal Yap a=true ->
evaluate(YU,dec_clock a)=(None,b) ->Yal Yap b=true ->
cut<clock b ->Valid a ->Valid b ->Yq6 a ->Yq6 b.

Lemma Ygvc head cut(Valid:S->Prop)n:
Yys 1 head=Some n ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Valid x) ->
Ygu1 head cut Valid ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Yq6 x.
Proof.
intros Meter Prior Step x Trace;induction Trace as[|a b P IH On Iter];intros Next After.
- exact(YjUb head n Meter).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
exact(Step a b P On Iter Next After(Prior a P On ltac:(lia))
(Prior b(QbE.prefix_next head a b P On Iter)Next After)(IH On ltac:(lia))).
Qed.

Lemma Yaw7(s t:S):Yl t=Yl s ->Yq6 s ->Yq6 t.
Proof.
intros Frame Old ev rec tail(E & R & Ch).
assert(C:YaK s ev rec tail).
{ rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
exact(conj E(conj R(Yim t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch))). }
split.
2:{ unfold saved_marks,saved_mark,QY.Yj;rewrite(f_equal(@memory 64 _)Frame:memory t=memory s);exact(proj2(Old ev rec tail C)). }
apply(YdKJ s t _(proj1(Old ev rec tail C))).
intros p r I b len.
change(YcJ(Yl t)p b len ->YcJ(Yl s)p b len).
now rewrite Frame.
Qed.
End Qbul.

Module QbYy.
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

 
Lemma Ygvl(s t:S)ev rec tail root stack hp:
spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->
YxP s tail ->(packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)) ->YeO9 s tail hp ->
Ya0 t ev rec ->YdV s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->
Yq6 t.
Proof.
intros C N Full Old Below(Et & Ct & _)Obs Advance e top rest(E & R & Chain).
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _ C
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
split;[|exact(YdHn s t ev rec tail root stack N Obs(proj2 Old))].
refine(Ygu4 s t ev rec tail hp(proj1 Old)Below _ Advance).
intros p r I.
destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(YZX s t ev p r High Fr Above(Full p r I)).
Qed.

Lemma YctX(s t:S)ev rec tail root stack bs tx msg fence first hp:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC s ev rec tail ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
Ya0 t ev rec ->YdV s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->
Yq6 t.
Proof.
intros C N(_ & Full & _)Old Read Chain H.
exact(Ygvl s t ev rec tail root stack hp(proj2(proj2 C))N Full(Old ev rec tail C)
(YeP1 s ev rec tail bs tx msg fence first hp C Read Chain H)).
Qed.

Lemma ordered_pop(s t:S)child top ev rec tail root stack bs tx msg fence first hp:
YaK s child top((ev,rec)::tail) ->
nested_frames root stack((child,top)::(ev,rec)::tail) ->
YtC s child top((ev,rec)::tail) ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((child,top)::(ev,rec)::tail) ->Yo s hp ->
Ya0 t ev rec ->YdV s t ev rec ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->
Yq6 t.
Proof.
intros C Nested(_ & Full & _)Old Read Chain H.
pose proof(YeP1 s child top((ev,rec)::tail)bs tx msg fence first hp C Read Chain H)as Bound.
destruct(Old child top((ev,rec)::tail)C)as((PrevOrd & _) & Marks).
assert(Order:packets_ordered s((ev,rec)::tail) /\saved_marks s((ev,rec)::tail)).
{ split;[exact PrevOrd|intros p r I;exact(Marks p r(or_intror I))]. }
pose proof(proj2(proj2 C))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
refine(Ygvl s t ev rec tail root stack0 hp Prev N _ Order _).
- intros p r I;exact(Full p r(or_intror I)).
- intros p r I;exact(Bound p r(or_intror I)).
Qed.
End QbYy.

Module QcI7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbGK QaIM Q1H QbzM QLW Qbul QbYy QaGf Qpx QbOA QbDe QbJ6 Q4v Q1l QL4 QY Qjf Qfq QeJ QaK QZ Qdi Qa1 Qca Qf7 Qcc QaE Qc6 QaD QbE QQ QbS Qbp QqM Qab Qkv QaH QcO Qzr Qagj Qsl Qni QeX QjA QN Q8x Qkf Qay.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import ListNotations.
Section Bank.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YjTD(s t:state 64 F)ev rec tail root stack l(op:word 8):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ypr(w2n op)=true ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
evaluate(Yz,s)=(None,t) ->Good s ->YaK s ev rec tail ->
Yek bs tx msg fence first s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yq6 s ->Yq6 t.
Proof.
intros Before After Check Fetch M N X Run Head Chain Read Res Old.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(Ycz s ev rec Exec)as Low.
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(logFields_refl s ev))Run)as(_ & _ & _ & Logs).
destruct(xinv_extended_bank_byteQ(Yef s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max
(conj X(fun b len R=>R))Run)as(_ & Del).
destruct(YaVk s t ev rec hp(w2n op)Check Fetch M Fr Low Gap H Max Exec Run)as(End & Obs).
refine(YctX s t ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X))Old Read Res H(proj1 End)Obs _).
intros b len Item;left;destruct Item as[S|(header & cap & Slot & Data & Size & Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P & R & C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
Qed.

Lemma YjUf(en out:state 64 F)root stack ev rec tail l(op:word 8):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(YtJ en op \/Ytl en op) ->
eval en Yan=Some(ValWord(w2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
evaluate(Yz,en)=(None,out) ->Good en ->YaK en ev rec tail ->
Yek bs tx msg fence first en ->Ycn en bs tx msg fence first((ev,rec)::tail) ->
Yq6 en ->Yq6 out.
Proof.
intros Before After Short Fetch M N Live Call Head Chain Read Res Old.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof Ps as(Act & Tl & _).
pose proof(Ycz en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & Al & Hi & _) & _) & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YaKY en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J & Cells).
assert(Foot:(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(YbYd en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(YcaU en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys & W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YdIK ev rec i Fe Gap I);now apply Cells. }
assert(Bank:Ydo en out ev rec).
{ destruct Short as[E|(other & Active & Test)].
- exact(YaqZ en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YD in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(YatK en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo & Obs).
assert(Own:forall a,YdW en ev a ->memory out a=memory en a).
{ intros a A;destruct(YxU en ev rec hp a(Yev en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(Yae4 ev rec a Fe Low Gap X)as(_ & Hd & _).
destruct X as[(_ & Lt & _)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YctX en out ev rec tail root stack bs tx msg fence first hp Chain N
Ps Old Read Res Hp(proj1 Wo)Obs _).
intros b len A;left;exact(YbBR en out ev rec Act Own b len A).
Qed.

Lemma YjT3(start head x y:state 64 F)j:
mapped head ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
QbE.driver_prefix head x ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
Yek bs tx msg fence first x ->Good x ->
evaluate(YU,dec_clock x)=(None,y) ->
source_work YI YU(dec_clock x)=Some j ->
Yq6 x ->~Yq6 y ->QbzM.log_pending(dec_clock x)y j.
Proof.
intros M Before After P Past Read Logs Run W Old Bad.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Past)as Sep.

destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & R) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Ycf head x P)).
destruct(Ynt _ _ _(proj1 Mx)Run W)as[Finish|(pc & u & b & w & Pc & Fetch & Call & Grade & End & Cost)];[now left|].
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hen.
pose proof(YmY bs tx msg fence first x en eq_refl Read)as Ren.
pose proof(Yaw7 x en eq_refl Old)as Oen.
pose proof(R ev rec tail(conj Ev(conj Cur Spill)))as Rt.
destruct(Ypr(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(Yaw7 u y End).
exact(YjTD
(Ybj(Ya2(dec_clock x))pc)u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(Yim(dec_clock x)en _ _ _ eq_refl Spill)))Ren(Yk0(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
destruct(classic(YbM(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in *;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(YtJ en b \/Ytl en b)).
{ intro Short;apply Bad;apply(Yaw7 u y End).
exact(YjUf en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen(conj Ev(conj Cur(Yim(dec_clock x)en _ _ _ eq_refl Spill)))Ren(Yk0(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Rt)Oen). }
change(~YtJ en b /\~Ytl en b);tauto.
Qed.
End Bank.
End QcI7.

Module Qcbm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcj0 Q1H QbzM QhR QcI7 Qbul QaGf Qpx Q4v QdA QaK Qdi Qa1 Qbj Qca Qak QaD QbE Qa5 QQ Qcy Qbp QaH QcO Qlg QN Qkf Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(Yfk start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YbRi(codes:list N) (s t:S)j:Prop:=
YbM s t j \/
(~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
~YtJ s b /\~Ytl s b /\
List.In(w2n b)codes).









End Boundary.
End Qcbm.

Module Qdyg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjY Qc03 Qc12 Qc04 QbeI QcH6 QcH7 QbOY QauF QaIM Q1H Qbul QbYy Qazo QaGf Qpx Q4v QbrE QblL QanK Qvg Q8y Quw QdA Qas QT Qfq Qan QaK Qa1 Qca QaE Qaj QuH QaD Qpb Qp1 QQ Qbp Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YjTN input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->Yq6 s ->Yq6 t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved Old.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(B:Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s)
by exact(conj N(conj J(conj(conj St L)Ix))).
destruct(YfPb input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as((Et & Ct & _) & _ & Obs).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold YD in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(YctX s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N
(proj1(proj2 X))Old Saved C Hp Stt Obs _).
enough(H:YaUR s t bs tx msg fence first ev hp).
{ destruct H as(Del & Vector).
intros base len[D0|(q & c0 & S0 & Data & Size & Small & Heap & Len)].
- destruct(Del base len D0);[left;now left|now right].
- destruct(Vector q base c0 S0 Data Size Small)as[(A & V & Z)|(Above & _)];[left;right;exists q,c0;auto 8|now right]. }
pose proof(proj1(proj2 X))as(Packet & _).
pose proof(proj2(proj2(proj2 X)))as Slot.
refine(YexU s ev l hp bs tx msg fence first t Slot _).
refine(YexL s ev rec l hp bs tx msg fence first main sys t lower
Ms(proj1 Live)Site Fetch Fr Gap(Ycz s ev rec Live)Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
change(List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Yeop input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(YfPc input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(YfPa input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Good Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
Theorem YjTv input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yek bs tx msg fence first s ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>saved_log_left s op) ->Yqy s t j(fun _ op=>Yb93 s op).
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;apply(Yaw7 u t End).
refine(YjTN input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After
(Y56 msg tx s en eq_refl Orders)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(YmY bs tx msg fence first s en eq_refl Ready) (Yaw7 x en eq_refl Edge)).
Qed.
End Qdyg.

Module Qb37.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QuN QaWa QaDB QcaP QbYy QaGf QjJ Q4v QI4 Qjf QeJ QaK Qcc QRg Qsg QQ QbS Qbp QqM Qt3 QJ QeX QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ybve(s t:S)ev rec tail root stack bs tx msg fence first hp:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC s ev rec tail ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
Ydo s t ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
Yq6 t.
Proof.
intros C N Pack Old Read Res H(Exec & Obs)Cells.
refine(YctX s t ev rec tail root stack bs tx msg fence first hp C N
Pack Old Read Res H(proj1 Exec)Obs _).
destruct(YaJ _ _ _ N)as((Fr & _) & _).
intros b len A;left;exact(Y6a s t ev rec Fr(proj1 Pack)Cells b len A).
Qed.

Lemma YjTR input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yz s ->
(w2n op=53 \/w2n op=86 \/w2n op=87) ->
eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
evaluate(Yz,s)=(None,t) ->Yq6 t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X))Old Read Res H _ _).
all:change(eval s Yan=Some(ValWord(n2w(w2n op))))in Fetch;
assert(Test:w2n op=53 \/exists c,w2n op=YED c)by
(destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]);
destruct Test as[Code|(c & Code)];rewrite Code in Fetch.
- exact(Yamj input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- exact(Yaj2 c s t ev rec Fetch M Fr Gap(proj1 X)Call).
- intros a A _;exact(YefL input ctxt s0 k s t root stack ev rec tail l D Site Fetch M N X Call a A).
- intros a A _;exact(YeC4 c s t root stack ev rec tail l Fetch M N X Call a A).
Qed.

Lemma YjTC input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yz s ->
YjQ op ->
eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
evaluate(Yz,s)=(None,t) ->Yq6 t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X))Old Read Res H _ _).
- exact(YRA input ctxt s0 k s t ev rec _ D Site(proj2(Yaj9 op Cases))Fetch M Fr Gap(proj1 X)Call).
- intros a A _;destruct(Yaj9 op Cases)as(Check & Price).
exact(Yfq6 input ctxt s0 k s t root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch M N X Res Call a A).
Qed.
End Qb37.

Module Qdyh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qcar QbpB Q2Q Qcap Qbii QhR Qb37 Qbul Qazo QaGf Qpx Qart Q4v Qbnu QanK QdA Qas QL4 QT Qan QaK QZ Qa1 Qca Qf7 QaE QuH QaD Qpb Qp1 Qbp Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YjTq input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\YdU s)) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yek bs tx msg fence first s ->Yq6 s ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
Yq6 t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Read Old Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp
(conj Ev(conj Cur Spill))N(proj1(proj2 X))Old Read C Hp _ _).
- destruct Kind as[Kind|(-> & Copy)].
+ destruct(YbBD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj(proj1 Xt)Obs).
+ destruct(YbGv input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
exact(conj(proj1 Xt)Obs).
- intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
destruct Kind as[Kind|(-> & Copy)].
{ exact(YbTf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YbYK input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)).
Qed.

Theorem YjTs input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yek bs tx msg fence first x ->
Yln x ->Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ b=>YarW s b) ->Yqy s t j(fun _ b=>YaZK s b).
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Read Fuel Old Bad Pending.
destruct Pending as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all: intro Kind;apply Bad;apply(Yaw7 u t End);
refine(YjTq input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo
D _ Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After Key
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start x en eq_refl(N.le_sub_l _ _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
(YmY _ _ _ _ _ x en eq_refl Read) (Yaw7 x en eq_refl Old)Fetch Call).
- now left.
- right;exact(conj Kind(proj1(YpZ x en Fuel eq_refl))).
Qed.
End Qdyh.

Module Qcj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QGw QDj QaeS Qb37 Qbul Qazo QaGf Qpx Qart Q4v Qa4o Qbnv QbrC QanK QbpE Qbrs QbwP Qvg Q8y QdA Qas QL4 QT Qel Qjf Qan QaK QZ Qa1 Qca Qf7 QaE QuH QaD Qpb QhE Qp1 Qai QJ Qac Qaa QN QG Qeu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YcZV(x t:S)j(R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>R s op) ->
(forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YU s Yz en ->
R s op ->test(w2n op) ->eval en Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,en)=(None,u) ->Yq6 en ->Yq6 u) ->
Yqy s t j(fun en op=>R s op /\~test(w2n op)).
Proof.
intros s Old Bad[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)]Step;[now left|right].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(Yaw7 u t End).
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call(Yaw7 x en eq_refl Old)).
Qed.

Theorem YjUe input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT s tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->Yq6 s ->Yq6 t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _)Fetch Call Saved Old.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold YD in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YQ5 ev rec a \/Yel ev rec a) ->Yen ev rec a ->
cellP s ev rec a(memory s a) ->
Yfe s t tx msg /\Ydo s t ev rec /\YeG s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(Ycaw input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(Ycaa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Yc5Q input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_ & Bank & _).
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N
(proj1(proj2 X))Old Saved C Hp Bank _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(proj2(W x(or_intror(conj Cls(conj Unt(conj Rx Skip))))Hand Cell)))).
Qed.

Theorem YjTy input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT x tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yek bs tx msg fence first x ->Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>YaZO s op) ->Yqy s t j(fun _ op=>saved_self_left s op).
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(YcZV x t j YaZO(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YjUe input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor _ Before After
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)Old).
change(YbT(Yl en)tx);rewrite Eq;exact Fields.
Qed.
End Qcj1.

Module Qdyi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qatc QaIM QaJS QbX6 Q1H QhR Qcj1 QbYy Qazo QaGf Qpx Q4v QblL QanK QbYh QdA Qga QcK Qa1 QaE QbQ QaD QQ QbS Qbp Qab QJ Qac Qaa QN QG Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YjTw(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:
let s:=dec_clock x in
mapped start ->reached QG.entry_call start YU s ->
Y7 x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
Yek bs tx msg fence first x ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->
Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>YaZN s op) ->Yqy s t j(fun _ op=>saved_log_left s op).
Proof.
intros s M At Ax Good Read Before After Sep Bank Fuel Edge Bad Pending.
refine(YcZV x t j YaZN(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
assert(Arena:Y7 en)by(change(Y7(Yl en));rewrite Eq;exact Ax).
pose proof(proj1(YpZ x en Fuel Eq))as Copy.
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Ytk start x en Eq Le Bank)as Bn.
destruct(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & Res) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:Yab en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold YD in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(Yub en ev Buf Arena(Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(Ybo en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydp en ev)as Al.
destruct(YarU start en u root stack ev rec tail l(w2n op)_ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
destruct Rt as(hp & _ & _ & _ & H & _ & Max & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
pose proof(Res ev rec tail Chain)as C.
pose proof(Yfm8 start en u root stack ev rec tail l(w2n op)_ _ bs tx msg fence first hp C H Max
(proj1(proj1 Head)ev Ev)M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as Origin.
exact(YctX en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X))Old(YmY _ _ _ _ _ x en Eq Read)C H(proj1 St)Obs
(YeGU en u ev rec l hp(proj2(proj2(proj2 X)))Origin)).
Qed.
End Qdyi.

Module Qdyj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQB QuN Qc0K Qcaq QbKk Qb37 QaGf Q4v Qjf QeJ QaK Qcc QQ QbS Qbp QJ QeX QN QG Qad QQQ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjTU input ctxt s0 k(s t:S)ev rec tail root stack bs tx msg fence first hp l(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yz s ->
(w2n op=64 \/w2n op=92) ->
eval s Yan=Some(ValWord(w2w op)) ->mapped s ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
evaluate(Yz,s)=(None,t) ->Yq6 t.
Proof.
intros D Site Cases Fetch M C N X Old Read Res H Call.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X))Old Read Res H _ _).
all:unfold w2w in Fetch;destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- exact(YRA input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap(proj1 X)Call).
- exact(Yapw input ctxt s0 k s t ev rec D Site Fetch M Fr Gap(proj1 X)Call).
- intros a A _.
exact(Yfqc input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N X Res Call a A).
- intros a A _.
exact(Yhia input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N X Res Call a A).
Qed.

Lemma YjTW(s t:S)ev rec tail root stack bs tx msg fence first hp l op:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yq6 s ->Yek bs tx msg fence first s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->
w2n hp<=scratchStart ->Ydo s t ev rec ->YdGa s t ev rec op ->Yq6 t.
Proof.
intros C N X Old Read Res H Max Bank(_ & _ & _ & Low & Cells).
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp C N
(proj1(proj2 X))Old Read Res H Bank _).
intros a A _;exact(YdKt s t root stack ev rec tail l hp N X H Cells
(fun x _ B=>Low x ltac:(lia))a A).
Qed.
End Qdyj.

Module Qdyk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwR Qci6 QbKk Q1H QbzM Qb37 Qbul Qdyj QaGf Qpx Q4v QanK QdA Qfq QeJ Qa1 Qca Qcc QaE QQ QSC QbS Qbp QjM QjI Qkv QaH Qsl Qor QJ QN QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YjTE input ctxt s0 k(x y:S)j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached QG.entry_call start YU(dec_clock x) ->
Y7 x ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(YU,dec_clock x)=(None,y) ->source_work YI YU(dec_clock x)=Some j ->
Yq6 x ->~Yq6 y ->QbzM.log_pending(dec_clock x)y j ->
Yqy(dec_clock x)y j(fun _ b=>YaFf(dec_clock x)b).
Proof.
intros D start M Iter Arena Sep Bank Read Logs Step W Old Bad[Clean|(NC & pc & b & Pc & Fetch & Other)].
{ now left. }
pose proof(YlC _ _(dec_clock x)y j pc(proj1 M)Iter Step W NC Pc)as Site.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)as Tick.
destruct Tick as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(Ynt(dec_clock x)y j(proj1 M)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
right;exists pc,b,u;refine(conj Pc(conj Fetch(conj _(conj Call(conj End _))))).
{ exact(YlC _ _(dec_clock x)y j pc(proj1 M)(reached_root _ _)Step W NC Pc). }
assert(Fail:~Yq6 u)by(intro Yes;exact(Bad(Yaw7 u y End Yes))).
pose proof(Yhz(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xe.
pose proof(Yk0(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Res.
pose proof(YmY bs tx msg fence first x en eq_refl Read)as Re.
pose proof(Yaw7 x en eq_refl Old)as Oe.
assert(C:YaK en ev rec tail)by exact(conj Ev(conj Cur(Yim(dec_clock x)en _ _ _ eq_refl Spill))).
pose proof(proj2(proj1 Logs)ev Ev)as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & Hp & _ & Max & _) & _) & _).
assert(LoadOk:YbB0(dec_clock x)b).
{ destruct Other as(I & E & Sht);refine(conj I(conj E(conj Sht _))).
assert(No:~(w2n b=53 \/w2n b=86 \/w2n b=87)).
{ intro Cases;apply Fail;exact(YjTR input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call). }
clear - No;tauto. }
assert(Ar:Ya1S(dec_clock x)b).
{ split;[exact LoadOk|intro Cases;apply Fail;exact(YjTC input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
assert(Look:YbB1(dec_clock x)b).
{ split;[exact Ar|intro Cases;apply Fail;exact(YjTU input ctxt s0 k en u ev rec tail root stack bs tx msg fence first hp l b D Site Cases Fetch M C Nest Xe Oe Re Res Hp Call)]. }
apply NNPP;intro Miss;apply Fail.
destruct Bank as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;change(YD x ev)in Ev;unfold YD in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
pose proof(Ycz en ev rec(proj1 Xe))as Low.
refine(YjTW en u ev rec tail root stack bs tx msg fence first hp l(w2w b)C Nest Xe Oe Re Res Hp Max _
(Yeb7 input ctxt s0 k D x pc u ev rec b Site Fetch M Fr Low Gap(proj1 Xe)Buf Arena Call Look Miss)).
assert(Kind:w2n b=81 \/exists rev,w2n b=YJ0 rev)by(apply NNPP;intro No;exact(Miss(conj Look No))).
unfold w2w in Fetch;destruct Kind as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(YaIB en u ev rec Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
- exact(YaXB input ctxt s0 k en u rev ev rec D Site Fetch M Fr Gap(proj1 Xe)Buf Arena Call).
Qed.
End Qdyk.

Module Qdyl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcaq Qbii QcHa Q1H QbzM Qj2 QhR Qdyk Qb37 Qbul QaGf Qpx Q4v QbjR QanK QdA Qau Qfq QeJ Qan QaK Qa1 Qca Qf7 Qcc QaE Qaj Qqd QQ QbS Qbp Qkv QaH Qsl QJ QjA Qaa QN Qaq QG Qay Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YjT6 input ctxt s0 k(x t:S)j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yln x ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->mapped x ->reached QG.entry_call start YU(dec_clock x) ->
Y7 x ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yek bs tx msg fence first x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(YU,dec_clock x)=(None,t) ->source_work YI YU(dec_clock x)=Some j ->
Yq6 x ->~Yq6 t ->QbzM.log_pending(dec_clock x)t j ->
Yqy(dec_clock x)t j(fun _ b=>YarW(dec_clock x)b).
Proof.
intros D start Meter Sponge PL Mx At Arena Sep Bank Read Logs Step W Old Lost Pending.
pose proof(YjTE input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo D Mx At Arena Sep Bank Read Logs Step W Old Lost Pending)as Mid.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Pre & _).
destruct Mid as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Yl4 en(w2n op)))as[Test|No].
2:{ destruct(YaCs en(w2n op)No(YcWU _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(YpZ x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz x ev rec Live)as Low.
pose proof(Yn _ _ _ _ _ _ At Site)as Hit.
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
pose proof(Yhz x en root stack ev rec tail l Nest eq_refl eq_refl Xs)as Xen.
pose proof(Yk0 x en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))as Cen.
pose proof(YmY bs tx msg fence first x en eq_refl Read)as Re.
pose proof(Yaw7 x en eq_refl Old)as Oe.
assert(C:YaK en ev rec tail)by exact(conj Ev(conj Cur(Yim x en _ _ _ eq_refl Spill))).
destruct Bank as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold YD in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yan=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (hp & old & fresh & warm & Ptr & _ & Max & BT & TF & FM & _) & _).
pose proof(YQB start en M(Yad guestAst _ s0 D)Hit)as KR.
destruct(Yadz input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap Ptr Max Call)
as(_ & Keys & Keep).
destruct(YbPd input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)
as(Bank & _).
destruct(YeGX input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(_ & Cells).
apply Lost;apply(Yaw7 u t End).
refine(Ybve en u ev rec tail root stack bs tx msg fence first hp C Nest(proj1(proj2 Xen))Oe Re Cen Ptr Bank _).
pose proof(proj1(proj1(proj2 Xen)))as Full.
intros z Z _;refine(YdKt en u root stack ev rec tail l hp Nest Xen Ptr Cells _ z Z).
intros a A Fit.
destruct(YIC en ev rec hp a(Yev en ev rec Full)Fr Ptr A Fit)as(base & len & R & Cw).
destruct Cen as(owns & _ & Res).
pose proof(proj2(Res ev rec(or_introl eq_refl)base len R)).
unfold YA in Cw;apply Keep;lia.
Qed.
End Qdyl.

Module Qdym.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QhR QEj Qb37 Qcj1 Qazo QaGf Qpx Qart Q4v Qbnv QanK QbYg Qto QbGJ Qbt9 Qvg Q8y QdA Qas QT QR6 QcK Qa1 QaE QaD Qpb QQ Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem YjTz input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>saved_self_left s op) ->Yqy s t j(fun _ op=>YaZM s op).
Proof.
intros s D start builder main M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad Pending.
refine(YcZV x t j saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)as(((H & Xs) & Chain) & _).
destruct(YoT bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as(_ & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof(proj1(YpZ x en Fuel Eq))as Copy.
pose proof(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)as Len.
pose proof(Yn _ _ _ _ _ _ At Site)as Here.
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM en ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo en ev 32)A). }
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
pose proof(layout_head_cache start en bs pl rows n bo arr tx log buf address msg fence first lo kb Key Len)as CacheHead.
refine(Ybve en u ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N
(proj1(proj2 X))Old(YmY _ _ _ _ _ x en Eq Ready) (Chain ev rec tail(conj Ev(conj Cur Spill)))Hp
(proj1(YaWd input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call))_).
intros z Own High.
destruct(YDs en root stack ev rec tail l hp N X Hp Hi z Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(Ybf5 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log builder msg fence first a b lower z
D M Base Sys Here Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch).
Qed.
End Qdym.

Module Qdyn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjC Qah QU Qax Qce QaK Qj5 Qdc Qmc QcWM QaH QN QlF Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ylod {F}(s t:state 64 F):
code s=Yi ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->
Yasg(globals s) ->Yasg(globals t).
Proof.
intros C Fetch Run Order.
destruct(YaQ YI Yz s)as(k & W).
set(en:=YaY s(n2w 85)).
assert(Op:Ya en(strlit "op")(w2w(n2w 85:word 8):word 64)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(fun z r=>YjUN en z(n2w 85)r C Op eq_refl Order)as Cursor.
destruct(YgY s t _ k C Fetch Run W)as(z & j & J & [(rv & Body & -> & _)|(exn & h & Body & Error & _)]).
- exact(Cursor z _ Body I).
- destruct(Cursor z _ Body I)as(rec & Cur & Ord).
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
assert(Cz:code caught=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
assert(Checks:excludes_site YB3 neutral Yve=true /\check_live false Yve=true /\YpF Yve)
by(vm_compute;repeat split;reflexivity).
destruct Checks as(Ex & Live & Safe).
exists rec;split.
+ rewrite(Yao _ _(proj2 active_writer_table)(Yve,caught)Cz eq_refl _ _ Error);exact Cur.
+ exact(YXc Yve caught t(w2n rec)None Cz Ex Live Safe Ord Error I).
Qed.
End Qdyn.

Module Qc2u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH3 Qdyn QY Qel Qgw QaK QZ Q37 Qap QaE QbQ QhE Qbp Qmc Qcf QbA QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YfbA {F}(s t:state 64 F)ev rec:=
forall a,YJz ev a ->scratchStart<=w2n a ->w2n rec<=w2n a ->
Yen ev rec a ->memory t a=memory s a.

Theorem YloH {F}(s t:state 64 F)ev rec l:
code s=Yi ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->
YG ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->Yab s ev ->
Ya0 t ev rec ->YfbA s t ev rec ->
(forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Y7L(w2n fp)(globals t)) ->
YdV s t ev rec /\placeP t ev rec l /\Yab t ev.
Proof.
intros C Fetch Run Fr Gap((St & Bank & Record) & Pl & Log)Buf Stack Watch Mono.
pose proof St as(E & R & _ & b & sp & cap & fp & top & B & _ & K & _ & _ & _ & _ & T & Fp & _ & Ord & _).
destruct Bank as(base & size & ptr & B0 & K0 & T0 & Top & Apart).
rewrite T in T0;injection T0 as <-;rewrite B in B0;injection B0 as <-;rewrite K in K0;injection K0 as <-.
assert(Order:Yasg(globals s))by(exists rec;split;[exact R|exists fp,top;auto]).
destruct(Ylod s t C Fetch Run Order)as(r & Cr & f & p & Fp' & Ptr & _ & Limit).
pose proof Stack as(Et & Rt & _);rewrite Rt in Cr;injection Cr as <-.
destruct Record as(e & r & A & Cur & _ & Low & _ & Saved).
unfold YD in E,A;rewrite E in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:YdV s t ev rec).
{ intros a(H & D).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct H as[(i & I & ->)|Large];[rewrite Yq by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite Yq in Band by lia;lia. }
assert(Keep:forall i,List.In i[8;24;32;40;88;232] ->Yj t ev i=Yj s ev i).
{ intros i I;cbn[List.In]in I;unfold Yj.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]];
intros j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Yq in Eq by lia;lia. }
split;[exact Obs|split].
- split.
+ split;[exact Stack|split].
* exists b,cap,p;rewrite !Keep by(cbn;auto 8);auto 8.
* exists ev,rec;split;[exact Et|split;[exact Rt|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Link:forall i,i<64 ->i<>32 ->memory t(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I Ne;apply Obs;split;[left;exists i;auto|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]. }
unfold Yj,Y8 in *;rewrite !Link by lia;exact Saved.
+ split;[intros u v D H;rewrite Keep in D,H by(cbn;auto 8);exact(Pl u v D H)|rewrite Keep by(cbn;auto 8);exact Log].
- destruct Buf as(w & Fw & Rest);destruct(Mono w Fw)as(w' & Fw' & Le).
exists w';split;[exact Fw'|].
unfold Yj in Keep;unfold Y8 in *;rewrite !Keep by(cbn;auto 8);lia.
Qed.
End Qc2u.

Module Qdyo.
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
Import Qc2u QL4 QZ Qap Qbp QqM Qjz QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.

Import ListNotations.

Lemma store_scratch {F}(s t:state 64 F)ev rec hp:
YAO s ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=scratchStart ->
YfbA s t ev rec ->
forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x.
Proof.
intros Pack Fr Gap Hp Hi Watch x Cell High.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;lia).
assert(Band:w2n rec+104<=w2n x /\(w2n x<w2n ev \/w2n x=w2n ev+88 \/w2n x=w2n ev+136)).
{ destruct(YxU s ev rec hp x Pack Fr Hp Cell)as[H|[H|[->| ->]]];rewrite ?Off by lia;lia. }
apply Watch;[|exact High|lia|split;[|intro Eq;rewrite Eq,R32 in Band;lia]];
intros i I Eq;cbn[List.In]in I;rewrite Eq,Off in Band by lia;lia.
Qed.
End Qdyo.

Module Qc2v.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QcaR QbTh QcaS QbGI QEj Qtj Q84 Q4v QaH3 Qvg Qc2u Qdyo Quw Qas QT QR6 Qgw QeJ Qan QuV QcK QaK QZ Q37 Qf7 QaE QbQ QaD Qpb QhE QQ QbS QqM Qai Qcf Qaf Qao QJ QaW QeR QeX Qaa QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.

Theorem Yhdd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yab s ev ->
YdV s t ev rec /\placeP t ev rec l /\Yab t ev /\
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & Slot & Account).
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & Position & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YJz ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t /\Ya0 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(YcrD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))
ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
- destruct(YcjP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))
ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt & Stack & _);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt & Stack).

assert(Watch:YfbA s t ev rec).
{ intros watch High Top Level Hand.
destruct Position as[Pos|Pos].
- exact(proj2(Ybuc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
- exact(proj2(YcjQ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks Reads Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call High Top Level Hand)).
}
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
assert(Mono:forall fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Y7L(w2n fp)(globals t)).
{ intros fp Fp.
pose proof(YaN _ _ _ _ Site)as Tick;rewrite Call in Tick;cbn[snd]in Tick.
refine(Ybd4 s t(w2n fp)lower None Code _ Call Logic.I ltac:(lia)_).
- intros p x args Sub Here LowX.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start x p lower M Base U P Al(Qaa.Yn _ _ _ _ _ _ At Sub)LowX).
- exists fp;auto using N.le_refl. }
destruct(YloH s t ev rec l Code Fetch Call Fr Gap(conj(proj1 X)(proj2(proj2 X)))Buf Stack Watch Mono)as(Obs & Place & Buffer).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
split;[exact Obs|split;[exact Place|split;[exact Buffer|]]].
exact(store_scratch s t ev rec hp(Yev s ev rec(proj1(proj1(proj2 X))))Fr Gap Hp Limit Watch).
Qed.
End Qc2v.

Module Qdyp.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaDB QhR Qcj1 QbYy Qazo QaGf Qpx Qtj Q4v Qpa QanK QbYg QbYh Qvg Q8y Qc2v QdA Qas QT QR6 Qan QuV Qa1 QaE QaD Qpb QQ Qai QJ Qaa QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YjTA input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>YaZM s op) ->Yqy s t j(fun _ op=>YaZN s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Pending.
refine(YcZV x t j YaZM(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
pose proof(YoT bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)as J.
pose proof(YmY bs tx msg fence first x en Eq Ready)as Target.
pose proof J as(Ix & (child & rr & a & b & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf).
pose proof St as(E' & _);pose proof(proj1 Se)as Ee.
unfold YD in Ev,E',Ee;rewrite Ev in E',Ee;injection E' as <-;injection Ee as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _).
rewrite <-(f_equal globals Eq:globals en=globals s)in Key.
destruct(Yhdd input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys(Yn _ _ _ _ _ _ At Site)Time N X(C ev rec tail Chain)
(proj1(YpZ x en Fuel Eq))J SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)Key
(proj1(proj2 Target)) (proj2(proj2(proj1 Ix)))Older Above Stop Target
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)Buf)
as(Obs & Place & Buffer & Hot).
refine(YctX en u ev rec tail root stack bs tx msg fence first hp Chain N
(proj1(proj2 X))Old Target(C ev rec tail Chain)Hp(proj1(proj1 Place))Obs _).
intros base len A;left;exact(Y6a en u ev rec Fr(proj1(proj1(proj2 X)))Hot base len A).
Qed.
End Qdyp.

Module Qdyq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qkh QhR QEj Qb37 Qcj1 Qazo QaGf Qpx Qart Q4v Qa4o Qbnu QaBZ QanK QbpE Qbud Qvg Q8y QbwX QdA Qas QL4 QY QT Qau QR6 Qjf QcK QaK QZ Qa1 Qf7 QaE Qaj QaD Qpb QQ Qbp Qai QJ Qac Qaa QN QG Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YjUj input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->Yq6 s ->Yq6 t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
Ydo s t ev rec /\YeG s t bs tx msg fence first /\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(Yzf ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YQ5 ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ycae input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(YIO s ev rec a _ Slot(conj Live eq_refl))). }
intros Read Old.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
refine(Ybve s t ev rec tail root stack bs tx msg fence first hp(conj Ev(conj Cur Spill))N
(proj1(proj2 X))Old Read(Chain ev rec tail(conj Ev(conj Cur Spill)))Hp(proj1(Watch 72(or_introl eq_refl)))_).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(Yd22 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell))).
Qed.

Theorem YjTB input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yln x ->Yek bs tx msg fence first x ->Yq6 x ->~Yq6 t ->
Yqy s t j(fun _ op=>YaZK s op) ->Yqy s t j(fun _ op=>YaZO s op).
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Read Edge Bad Pending.
refine(YcZV x t j YaZK(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call Old.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YjUj input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY _ _ _ _ _ x en Eq Read)Old).
- change(YbT(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qdyq.

Module Qdyr.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q1H QbzM QhR Qdyh Qdyi Qdyl Qcj1 Qdym Qdyp Qdyq QaGf Qpx Qtj Q4v QblL QanK Qvg QdA Qas QT QR6 Qan QuV Qa1 QaD Qpb QQ Qab Qai QaH QJ Qaa QN QG Qay Qaz QdZ Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YjUo input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq6 x ->~Yq6 t ->
Y7 x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->
QbzM.log_pending s t j ->Yqy s t j(fun _ op=>saved_log_left s op).
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending.
pose proof(Yn _ _ _ _ _ _ Sys At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof(proj2(proj1(proj2 Before)))as Fields.
refine(YjTw start x t bs pl rows n bo arr tx log buf address msg fence first lo j
M Hit Arena Good Ready B After Sep Bank Fuel Edge Bad _).
refine(YjTA input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad _).
refine(YjTz input ctxt s0 k lower sys x t bs pl rows n bo arr tx log buf msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint B After Key Ready Layout Edge Bad _).
refine(YjTy input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)Fields B After Layout Sep Bank Joint Ready Edge Bad _).
refine(YjTB input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time B After Fields Key Early PL Layout Sep Bank Joint Fuel Ready Edge Bad _).
refine(YjTs input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo j
D Sys At U P Time ltac:(lia)B After KeyGap Sep Bank Joint Ready Fuel Edge Bad _).
exact(YjT6 input ctxt s0 k x t j bs pl rows n bo arr tx log buf address msg fence first lo
D Fuel SP PL Mx Hit Arena Sep Bank Ready Good Run W Edge Bad Pending).
Qed.
End Qdyr.

Module Qc2w.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb36 QaIM Q1H QbzM QhR Qcbm Qdyg Qdyr Qazo QaGf Qpx Qho Qtj Q4v Qvg Q8y QdA Qas QT QR6 Qan QuV Qa1 QaD Qpb QQ Qai QaH QJ QN QG Qay Qaz QdZ Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YjTo input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->

Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq6 x ->~Yq6 t ->
Y7 x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->
Yez bs pl rows n bo arr tx log builder msg fence first(dec_clock t) ->
QbzM.log_pending s t j ->YbRi YaiB s t j.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Post Pending.
pose proof(YjUo input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Ready Layout Edge Bad Arena Good Run W Pending)as Mid.
destruct(YjTv input ctxt s0 k sys lower x t bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys At U P Time ltac:(lia)
(YmY bs tx msg fence first x s eq_refl Ready)
(proj1(proj2 Before))
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x s eq_refl Good)
B After(YiR _ x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After eq_refl Layout)Post
(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep)
(Ytk _ x s eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)Joint Edge Bad Mid)
as[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|].
destruct Pending as[Finish|(NC & _)];[now left|right;split;[exact NC|]].
destruct Other as((((((((Filter & Accounts) & Ext) & Store) & Self) & LoadNo) & Sstore) & Logs) & Kill).
destruct Filter as(AfterMem & Bytes).
destruct AfterMem as((((Bytes0 & NotEarly & Short & _) & _) & _) & _).
exists pc,op;refine(conj Pc(conj Fetch(conj NotEarly(conj Short _)))).
clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold Yfi in Bytes;cbn[List.In]in Bytes.
unfold YaiB;cbn[List.In];lia.
Qed.
End Qc2w.

Module QbG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QatA QnJ Q8y QT QU Qdu Qdi Qa1 Qbj Qca Qc6 QbE Qa5 QQ QaQ Qcy Qab QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body := (Yh guestFn_process_unchecked_system_transaction).

Lemma Yh4D {F}(head a b:state 64 F):
QbE.driver_prefix head a ->QbE.driver_prefix head b ->
clock a=clock b ->a=b.
Proof.
intros A B Eq.
set(C:=fun z:state 64 F=>clock z=clock a ->a=z).
assert(Trace:forall t,QbE.driver_prefix head t ->clock a<=clock t ->layout_trace head C t).
{ intros t P;induction P as[|x y Pr IH On Step];intro Le;[constructor|].
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T.
exact(layout_next head C x y(IH ltac:(lia))Pr On ltac:(unfold C;lia)Step). }
exact(Yd2m head C a b(Trace a A(N.le_refl _))B(fun _=>eq_refl)ltac:(lia) (eq_sym Eq)).
Qed.

Lemma YetN {F}(s t mid:state 64 F)k:
code s=Yi -> evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some k ->
evaluate(Ygf,Ya2 s)=(None,mid) ->Ya mid(strlit "done")(n2w 1) ->
YbM s t k.
Proof.
intros C E W Sel Done.
destruct(YatD _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(YaaR _ _ _ _ _ Body B)as(mid0 & j & h & Select & J & Finish & H & ->).
change(evaluate(Ygf,Ya2 s)=(None,mid0))in Select.
rewrite Select in Sel;injection Sel as ->.
destruct(YaBe _ _ _ Select J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Select|];split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]].
change(k=2+(1+j+h))in K;lia.
- destruct(YQv _ _ Call)as(byte & Byte).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N).
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcP,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.

Theorem YiEg {F}(head mid b:state 64 F):
mapped head ->reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->YWt head mid b ->
exists x z j,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,z) /\Yal Yap z=true /\
clock z=clock b /\Yl b=Yl z /\
source_work YI YU(dec_clock x)=Some j /\YbM(dec_clock x)z j.
Proof.
intros M Hit Done Run(pre & next & Pr & Enter & Iter & Next & _ & _ & Tick & _).
destruct(Yc3N head mid(proj1 M)Hit)as(x & Past & On & Sel).
set(z:=YcP(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YU,dec_clock x)=(None,z)).
{ unfold z.
change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(Ygf,?st)]=>change(evaluate(Ygf,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(YaQ YI YU(dec_clock x))as(j & W).
assert(Ident:z=next)by exact(Yh4D head z next(prefix_next head x z Past On Step)
(prefix_next head pre next Pr Enter Iter)Tick).
exists x,z,j;refine(conj Past(conj On(conj Step(conj _(conj eq_refl(conj eq_refl(conj W _))))))).
- now rewrite Ident.
- exact(YetN(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Ycf head x Past)))Step W Sel Done).
Qed.
End QbG6.

Module Qdys.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDo QcIz Qcbm QnJ QT QU Qbd Qbwf QaK Qdi Qa1 Qbj Qca Qak QaZ QbE Qa5 QaQ Qcy QaH QcO Qaf QJ Qac QalC QbG Qaa QN QG Qay QawQ QZd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body := (Yh guestFn_process_unchecked_system_transaction).

Lemma YiwP {F}(u x:state 64 F):
follows_route dispatch_edges YU u Yz x ->
exists pc,eval u(Ya7(strlit "ev")0)=Some pc /\x=Ybj(Ya2 u)pc.
Proof.
intros R.
destruct R as(q & a & Q & A & R);injection Q as <-.
destruct R as(q & b & Q & B & R);injection Q as <-.
assert(a=Ya2 u).
{ exact(YgUY _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct R as(q & c & Q & C & R);injection Q as <-.
destruct R as(q & d & Q & D & R);injection Q as <-.
destruct R as(q & e & Q & E & R);injection Q as <-.
destruct R as(q & f & Q & F0 & R);injection Q as <-.
destruct R as(q & g & Q & G & _ & ->);injection Q as <-.
inversion C;subst;inversion D;subst;inversion E;subst;inversion F0;subst;inversion G;subst.
match goal with H:eval _(Const _) = Some _ |- _ =>injection H as <- end.
eexists;split;[|reflexivity];assumption.
Qed.

Lemma Yiwq {F}(u x y z:state 64 F)j:
follows_route dispatch_edges YU u Yz x ->
code x=Yi ->evaluate(Yz,x)=(None,y) ->~YbM u z j.
Proof.
intros Path Code Call(mid & t & r & Step & Done & _).
destruct(YgU6 u x y Path Code Call)as(v & Sel & Frame & T & Keys).
rewrite Step in Sel;injection Sel as <-.
unfold Ya in Done;rewrite(Keys _(or_introl eq_refl))in Done.
pose proof(YaS u(strlit "done")(n2w 0))as Off.
unfold Ya in Off;unfold Ya2 in Done;rewrite Off in Done;discriminate Done.
Qed.

Import SourceSemantics.

 
Theorem YiEj(start sys head a b:state 64 HostMemory.HostMemory) (op:word 8)codes:
code start=Yi ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->YWt head a b ->
List.In(w2n op)codes ->~Yer a op ->
exists x y j,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\
clock y=clock b /\Yl b=Yl y /\
source_work YI YU(dec_clock x)=Some j /\
YbRi codes(dec_clock x)y j.
Proof.
intros C Base Hd At Fetch Run(pre & next & _ & _ & _ & Next & _ & _ & Tick & _)I Price.
destruct(YasZ _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity)C Base(Yn _ _ _ _ _ _ Hd At))as(iter & Seen & R).
destruct(YfcT start sys iter C Base Seen)as(h & x & Visit & Past & On & Eq).
assert(h=head)by(exact(YVj sys h head(YN _ _ C _ _ Base)Visit Hd)).
subst h iter.
pose proof(YN _ _ C _ _(Yn _ _ _ _ _ _ Base(Yn _ _ _ _ _ _ Hd At)))as Code.
destruct(YgU2 _ a b R Code Run)as(y & Step & Frame & T & Guard).
destruct(YaQ YI YU(dec_clock x))as(j & W).
exists x,y,j;refine(conj Past(conj On(conj Step(conj _(conj T(conj(eq_sym Frame)(conj W _))))))).
- destruct(YeF next Next)as(v & _ & _ & Pos).
unfold Yal in On|-*;rewrite Guard,T,Tick.
change(eval(dec_clock x)Yap)with(eval x Yap).
rewrite(proj2(N.eqb_neq _ _)Pos).
destruct(YeF x ltac:(exact On))as(w & G & NW & _).
rewrite G in On|-*.
apply Bool.andb_true_iff in On;apply Bool.andb_true_iff;split;[exact(proj1 On)|reflexivity].
- right;split;[exact(Yiwq _ _ _ _ j R Code Run)|].
destruct(YiwP _ _ R)as(pc & Pc & ->).
exists pc,op;refine(conj Pc(conj Fetch(conj _(conj _ I)))).
+ intro Early;apply Price;right;left;exact Early.
+ intro Short;apply Price;right;right;exact Short.
Qed.
End Qdys.

Module Qc2x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QbG6 Qdys Qcbm QbG5 QnJ Qas QT Qa1 Qbj QbE Qa5 QQ QaQ Qbp Qgf QaH QcO QJ QN QG Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@YlD HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>Yee x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (Ys1(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiEv(start sys head:S)cut codes:
let main:=Yh guestFn_process_unchecked_system_transaction in
code start=Yi ->mapped head ->reached QG.entry_call start main sys ->reached main sys driver head ->
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
clock y=cut ->source_work YI YU(dec_clock x)=Some j ->
YbRi codes(dec_clock x)y j ->RH y) ->
YaMB bs pl rows n bo arr tx log builder msg fence first codes head cut.
Proof.
intros main C Mh Sys Path Read;split.
- intros a b Hit Done Run End Origin _ _ _.
destruct(YiEg head a b Mh Hit Done Run Origin)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Clean).
exact(Y1Q bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next(eq_trans Time End)Work(or_introl Clean))).
- intros a b op Hit Fetch Run End Origin _ _ In.
assert(Recover:~Yer a op ->RH b).
{ intro Price.
destruct(YiEj start sys head a b op codes C Sys Path Hit Fetch Run Origin In Price)
as(x & y & j & Pr & On & Step & Next & Time & Frame & Work & Case).
exact(Y1Q bs pl rows n bo arr tx log builder msg fence first y b Frame
(Read x y j Pr On Step Next(eq_trans Time End)Work Case)). }
split;[intros _ _ _ _ No _;exact(proj1(Recover No))|intros _ _ _ _ _ No;exact(proj2(Recover No))].
Qed.
End Residual.
End Qc2x.

Module Qc2y.
Import Qci7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDo QcIz Qcbm QnJ QT QU Qbd Qbwf QaK Qdi Qa1 Qbj Qca Qak QaZ QbE Qa5 QaQ Qcy QaH QcO Qaf QJ Qac QalC QbG Qaa QN QG Qay QawQ QZd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SourceSemantics.
Import QbrE QanK Qdi Qa8r Qho QcO Qsg QBL Qer Qd6.
Import QQ Qkf Qb36 Qor Qa4n.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yfcp(s t:S)j:
mapped s ->evaluate(YU,s)=(None,t) ->
source_work YI YU s=Some j ->
YbRi YaiB s t j ->
YbM s t j \/YSr s t.
Proof.
intros M Run W[Finish|(NC & pc & op & Pc & Fetch & NE & NS & Bytes)];[now left|right].
destruct(Ynt s t j(proj1 M)Run W)as[Finish|(q & u & byte & k & P0 & B0 & Call & Grade & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(YlC _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W NC Pc)as Site.
set(en:=Ybj(Ya2 s)pc)in *.
assert(Early:~YtJ en op)by exact NE.
assert(Short:~Ytl en op)by exact NS.
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes.
unfold YaiB in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] & J)|([] & Sw)]]]]];try(cbn[YED YJL]in *;lia).
exact(YeEj op Launch Test).
Qed.
End Qc2y.

Module QbjW.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qma QY QAB QbA Qax2 Qgw Qia QoU QcW QZ Qa1 Qbj Qcc QaE QbE Qa5 Qji QbS Qcy Qkv Qt3 Qlg Qbh Qjp QnQ.
Import QbgB Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Definition Y8D(s:S):Prop:=
forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->saved_mark s r.

Lemma YeUd(s t:S):Yx t=Yx s ->Y8D s ->Y8D t.
Proof.
intros Eq Old;unfold Y8D,saved_mark,Yj.
rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);exact Old.
Qed.

Lemma YeT6(entry final t:S)child cr sp prev:
w2n cr+104<=w2n child ->w2n sp<=w2n prev ->
Yj entry cr 48=panSem.Word sp ->Yj entry cr 8=panSem.Word prev ->
FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) ->
YdV entry final child cr ->Yx t=Yx final ->Y8D t.
Proof.
intros Gap Bound Saved Link C Obs Back;apply(YeUd final t Back).
intros r R;rewrite C in R;injection R as <-;right.
change(w2n(theWord(Yj final cr 48))<=w2n(theWord(Yj final cr 8))).
assert(K:forall i,i<64 ->i<>32 ->Yj final cr i=Yj entry cr i).
{ intros i B D;exact(Obs _(Y2L child cr cr i Gap(or_introl eq_refl)B D)). }
rewrite !K by lia;rewrite Saved,Link;exact Bound.
Qed.
End QbjW.

Module Qbiq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qyr QXo QTg QQ QjA QN Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.


Definition YbXA {F}(s:state 64 F)ev:Prop:=
forall top,Yo s top ->forall b len,Yef s ev b len ->
24<=len /\w2n b+len<=w2n top.

Lemma YdPS {F}(s:state 64 F)ev tab k n o c size stride:
Yj s ev 136=panSem.Word tab ->Ymt s tab k n o c size stride ->
YbXA s ev.
Proof.
intros Pub(keys & nodes & ord & pos & next & root & tag & cap & (_ & Head & Lay & _) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)
top Ptr b len(d & x & y & z & q & Sl & K0 & N0 & O0 & C0 & Bound & Low & -> & End).
rewrite Pub in Sl;injection Sl as <-.
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ks)in K0;injection K0 as <-.
rewrite(proj2 Ns)in N0;injection N0 as <-.
rewrite(proj2 Os)in O0;injection O0 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C0;injection C0 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Place as[(_ & _ & _ & _ & A & _)|(_ & A & B & hp & H & U & _)].
- change(w2n Yy)with scratchStart in A;lia.
- unfold Yo in Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Qbiq.

Module Qa9P.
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
Import QaGf Qbiq Qt3 QnQ Qf7 Qad QjA QTi Qaq QY Qyr Qxo QT QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YdIZ(s:state 64 HostMemory)ev rec tail:
packets_ordered s((ev,rec)::tail) ->Ycp s ev rec ->YxP s tail ->
Yba8 s ev tail.
Proof.
intros(_ & Order) (tab & ok & on & oo & oc & size & stride & Pub & R & (Lo & ON & NK & KT & _) & _)Tl
tab0 st Tab St Sm p r b len I Rel a(Base & Bound).
rewrite Pub in Tab;injection Tab as <-.
destruct(YeXm _ _ _ _ _ _ _ _ R)as(S8 & SB).
rewrite S8 in St;injection St as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst st.
destruct(Tl p r I)as(d & k & n & o & c & z & w & Pd & Rd & _).
assert(Low:w2n a+8<=scratchStart).
{ destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (hp & Hp & _ & Limit) & _).
pose proof(YdPS s p d k n o c z w Pd Rd hp Hp b len Rel)as(_ & End).
change(w2n hp<=scratchStart)in Limit;lia. }
intros keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
change(w2n Yy)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & top & Pt & End & Limit)].
- subst ok on oo oc;unfold Ysv;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.

assert(Seg:Yef s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
pose proof(Order _ _(or_introl Seg)p r I b len(or_introl Rel))as Earlier.
unfold Ysv;repeat split;left;lia.
Qed.
End Qa9P.

Module Qa0a.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QOF Qku QasW QatA QaGf Qa9P QY Qia Qf7 Qcc QaE QajJ QbS Qt3 Q96 QTj QeX Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Parameters.

Import ListNotations.

Definition Yb5C(t:S)ev rec :=
exists l,YBC t ev rec l /\Yj t ev 88=panSem.Word l.

Lemma Yjp3(start s t:S)ev rec tail root stack bs tx msg fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YlF s t ev rec ->YRD start t ->Yq6 t ->
YtC t ev rec tail ->parked_packets t tail ->
Ycn t bs tx msg fence first((ev,rec)::tail) ->
Yb5C t ev rec ->
(~YD t ev ->~YGE t /\
forall c r,YD t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
Ycp t c r /\Yb5C t c r) ->
YuN start t bs tx msg fence first /\
forall c r frames,YaK t c r frames ->frames=tail \/frames=(ev,rec)::tail.
Proof.
intros C N(Obs & _ & Route)Bank Order(Fp & Tl & Sep)Park Res Parent Child.
pose proof(Yo4 s t ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & m & Et & Ct & _ & _ & Below & NZ & Link & _)].
- destruct Parent as(l & Place & Slot).
split.
+ exact(Yc5O start t ev rec tail l bs tx msg fence first Bank
(conj Et(conj Ct Sp))Res Fp Tl Sep Place Slot Park).
+ intros c r frames(E & R & Chain).
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;now left.
- assert(Diff:~YD t ev).
{ unfold YD in *;intro E;rewrite Et in E;injection E as <-.
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _);lia. }
destruct(Child Diff)as(Empty & Ready).
destruct(Ready child fresh Et Ct)as(Full & l & Place & Slot).
pose proof(spill_child t child fresh ev rec kind m _ NZ Link Sp)as Ch.
assert(Ct0:YaK t child fresh((ev,rec)::tail))by exact(conj Et(conj Ct Ch)).
pose proof(YccB t ev rec tail Fp Tl)as All.
split.
+ refine(Yc5O start t child fresh _ l bs tx msg fence first Bank Ct0 _ Full All
(YdIZ t child fresh _(proj1(Order _ _ _ Ct0))Full All)Place Slot
(conj Parent(conj Sep Park))).
destruct Res as(owns & T & Kept);exists owns;split;[exact T|].
intros p r[Pair|I]b len Rel.
* injection Pair as <- <-;exfalso;apply Empty;exists child;split;[exact Et|left;exists b,len;now left].
* exact(Kept p r I b len Rel).
+ intros c r frames(E & R & Chain).
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t child fresh _ Ch _ Chain)as Eq;injection Eq as <-;now right.
Qed.
End Qa0a.

Module Qc2z.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qma QaGf Qax2 Qgw Qia QoU QcW QZ Qa1 Qbj Qcc QaE QbE Qa5 Qji QbS Qcy Qkv Qt3 Qac Qlg Qbh Qjp QnQ.
Import QasW QatA QaDB QqM.
Import QbgB.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qbul.
Import Parameters.

 
Lemma YjTS(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YtC s ev rec tail ->Yq6 s ->YlF s t ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YD t ev ->~YGE t /\forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->saved_mark t r) ->Yq6 t.
Proof.
intros C N Pack Old(Obs & _ & Route)Cells Fresh.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(Y6a s t ev rec Fr(proj1 Pack)Cells)as Parent.
destruct Route as[(Et & Ct & _)|(child & fresh & kind & msg & Et & Ct & _ & _ & Below & NZ & Link & _)].
- intros e top rest(E & R & Chain).
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & _ & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
pose proof(proj1(proj2 Pack))as Full.
split;[|exact(YdHn s t ev rec tail root stack N Obs(proj2(Old ev rec tail C)))].
apply(YdKJ s t _(proj1(Old ev rec tail C))).
intros p r[Pair|I].
+ injection Pair as <- <-;exact Parent.
+ destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fp).
exact(YZX s t ev p r High Fp Above(Full p r I)).
- assert(Diff:~YD t ev).
{ unfold YD in *;intro E;rewrite Et in E;injection E as <-;lia. }
refine(YjT5 s t ev rec tail root stack child fresh kind msg C N Pack Old Et Ct(proj2(Fresh Diff)fresh Ct)NZ Link Obs Parent _).
intros b len Alloc;apply(proj1(Fresh Diff)).
+ exists child;split;[exact Et|left;exists b,len;exact Alloc].
Qed.
End Qc2z.
