From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.

Module Qc7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Lemma stores_above(ws:list(word_lab 64))addr m m' floor :
floor<=w2n addr -> mem_stores addr ws ordinaryDomain m=Some m' ->
forall a,w2n a<floor -> m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m Low E a Below;cbn[mem_stores]in E.
- injection E as <-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YBS _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
assert(Next:floor<=w2n(addr+byte.bytes_in_word)%w).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ Next E a Below),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma Ysh {F} (s t:state 64 F)e value addr floor :
mapped s -> eval s e=Some(ValWord addr) -> floor<=w2n addr ->
evaluate(Store e value,s)=(None,t) -> forall a,w2n a<floor -> memory t a=memory s a.
Proof.
intros M A Low E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s value);[|discriminate].
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as <-|discriminate];exact(stores_above _ _ _ _ _ Low W).
Qed.
Lemma YkX9 {F} (s t:state 64 F)q floor :
mapped s -> Ya s(strlit "rec")q -> floor<=w2n q -> w2n q+24<=dimword 64 ->
evaluate(Yc7L,s)=(None,t) ->
globals t=globals s /\ forall a,w2n a<floor -> memory t a=memory s a.
Proof.
intros M Q Low Room B.
destruct(Ya3 _ _ _ _ B)as(s1 & W0 & B1).
destruct(Ya3 _ _ _ _ B1)as(s2 & W8 & B2).
destruct(Ya3 _ _ _ _ B2)as(s3 & W16 & B3).
destruct(Ya3 _ _ _ _ B3)as(s4 & Top & B4).
destruct(Ya3 _ _ _ _ B4)as(s5 & Pos & End).
destruct(Ybi _ _ _ _ W0)as[L1 G1];destruct(Ybi _ _ _ _ W8)as[L2 G2];destruct(Ybi _ _ _ _ W16)as[L3 G3].
assert(Q1:Ya s1(strlit "rec")q)by(unfold Ya;rewrite L1;exact Q).
assert(Q2:Ya s2(strlit "rec")q)by(unfold Ya;rewrite L2;exact Q1).
pose proof(Ysh _ _(Var Local(strlit "rec"))_ q floor M Q Low W0)as M0.
pose proof(YP _ _ _ _ W0 M)as M1.
pose proof(Ysh _ _ _ _ _ floor M1(Ybc _ _ _(n2w 8)Q1)ltac:(rewrite Yq by lia;lia)W8)as M8.
pose proof(Ysh _ _ _ _ _ floor(YP _ _ _ _ W8 M1) (Ybc _ _ _(n2w 16)Q2)ltac:(rewrite Yq by lia;lia)W16)as M16.
destruct(YcU _ _ _ _ Top)as(? & _ & ->);destruct(YcU _ _ _ _ Pos)as(? & _ & ->);destruct(YcU _ _ _ _ End)as(? & _ & ->).
cbn[set_var set_locals globals memory];split;[congruence|intros a Below;rewrite M16,M8,M0 by assumption;reflexivity].
Qed.

Definition Ya1c {F} hp fp ceiling(s:state 64 F) :=
exists sp,YaL s hp fp sp /\ YbK hp fp sp /\ w2n sp<=ceiling.
Local Opaque Yi evaluate.
Theorem YgIQ {F} (s t:state 64 F)hp fp ceiling :
mapped s -> Ya1c hp fp ceiling s ->
evaluate(Yaca,s)=(None,t) ->
Ya1c hp fp ceiling t /\ YabU s t(w2n fp).
Proof.
intros M(sp & Ptrs & Order & Ceiling)E;destruct Ptrs as(H & Fp & Sp).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Be & _).
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change(Some[ValWord(n2w 24)]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Ye5q in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
assert(Narg:Ya entry(strlit "n") (n2w 24)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yya _ entry z ret(proj1 M)Narg B)as(old & low & Old & Lower & Above & Room & -> & Mem & Globals).
change(globals entry)with(globals s)in *;rewrite Sp in Old;injection Old as <-;rewrite Fp in Lower;injection Lower as <-.
assert(Ord:w2n fp<=w2n sp)by(unfold YbK in Order;tauto).
specialize(Room Ord);change(w2n(n2w 24:word 64))with 24 in Room.
set(q:=Ypx(n2w 24)sp)in *.
match type of U with evaluate(_,?st)=_=>set(start:=st)in U end.
assert(Q:Ya start(strlit "rec")q)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YkX9 start u q(w2n fp) (YP _ _ _ _ B M)Q Above ltac:(pose proof(w2n_lt sp);lia)U)as(G & NoWrite).
split.
- exists q;split.
+ unfold YaL;change(globals(YcP _ _ _))with(globals u);rewrite G;change(globals start)with(globals z);rewrite Globals,!FLOOKUP_UPDATE;auto.
+ split;[|lia];unfold YbK in *;destruct Order as(lo & cap & floor & ord & endsp & Ah & Af & As0);repeat split;try assumption;try lia.
unfold q,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64) << 3)%w;rewrite <-align_bitwise_and;apply aligned_align.
- split;[exact Dom|split;[exact Be|]];intros a Below;change(memory u a=memory s a);rewrite NoWrite by assumption;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qc7.

Module QiZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qc7 Qcv Qag QaFZ.
Definition region {F} (orig s:state 64 F)hp fp ceiling :=
mapped s /\ Ya1c hp fp ceiling s /\ YabU orig s(w2n fp).
Definition successful(r:option(result 64)) :=
match r with None|Some panSem.Continue|Some panSem.Break|Some(panSem.Return _)=>True|_=>False end.
Definition Yazr {F} (p:prog 64) := forall(orig s t:state 64 F)hp fp ceiling r,
region orig s hp fp ceiling -> evaluate(p,s)=(r,t) -> successful r -> region orig t hp fp ceiling.
Lemma region_same {F} (orig s t:state 64 F)hp fp ceiling :
region orig s hp fp ceiling -> memaddrs t=memaddrs s -> be t=be s -> code t=code s ->
memory t=memory s -> globals t=globals s -> region orig t hp fp ceiling.
Proof.
intros([C D] & (sp & Ptr & Ord & Cap) & Dom & Be & Mem)D' Be' C' M G.
unfold region,Ya1c,YabU,mapped;split;[split;congruence|split].
- exists sp;unfold YaL in *;rewrite G;auto.
- repeat split;try congruence;intros a A;rewrite M;apply Mem,A.
Qed.
Lemma YdQP {F} (s u t:state 64 F)floor :
YabU s u floor -> YabU u t floor -> YabU s t floor.
Proof. intros(D & B & M) (D' & B' & M');split;[congruence|split;[congruence|intros a A;rewrite M',M by assumption;reflexivity]]. Qed.
Lemma region_read {F} p : @Y1L F p -> @Yazr F p.
Proof.
intros Read orig s t hp fp cap r Pre E _;pose proof(Read _ _ _(proj1(proj1 Pre))E)as MG;unfold Yx in MG;injection MG as M G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);eapply region_same;[exact Pre|exact D|exact B|exact(evaluate_code_invariant _ _ _ _ E)|exact M|exact G].
Qed.
Lemma YkCe {F} : @Yazr F Yaca.
Proof.
intros orig s t hp fp cap r(M & Arena & Keep)E ok;destruct r as[res|].
- destruct res;try contradiction;pose proof(Yaod Yaca eq_refl _ _ _ E);contradiction.
- destruct(YgIQ _ _ _ _ _ M Arena E)as(A & W);split;[exact(YP _ _ _ _ E M)|split;[exact A|exact(YdQP _ _ _ _ Keep W)]].
Qed.
Lemma region_seq {F} p q : @Yazr F p -> @Yazr F q -> @Yazr F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as <- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma region_if {F} g p q : @Yazr F p -> @Yazr F q -> @Yazr F(If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as <- <-;contradiction];destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YkBY {F} key shape e p : @Yazr F p -> @Yazr F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma YkBN {F} key shape fn args p :
@Y8A F fn -> @Yazr F p -> @Yazr F(DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:A;injection E as <- <-.
pose proof(region_read pc(Read _ _ _ _ L)orig(set_locals ls(dec_clock s))z hp fp cap _ Pre B Logic.I)as Post.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Post A ok)end.
Qed.
Lemma YkCo {F} g p : @Yazr F p -> @Yazr F(While g p).
Proof.
intros P orig s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[|injection E as <- <-;exact Pre].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[o u]eqn:A;pose proof(evaluate_clock _ _ _ _ A)as spent;cbn[clock dec_clock set_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all: first[injection E as <- <-;exact(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)|apply(IH(clock u)ltac:(lia)u eq_refl t hp fp cap r(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)E ok)].
Qed.
Ltac validator_effect :=
first[exact YkCe|apply region_read;apply(Yf6 _ YgZ);reflexivity|
apply YkBY;validator_effect|apply region_seq;validator_effect|apply region_if;validator_effect|
apply YkBN;[exact YczJ|validator_effect]|
apply YkCo;validator_effect].
Theorem YlHp {F} : @Yazr F(Yh guestFn__rlp_validate_items_body).
Proof. unfold Yh;cbn[guestFn__rlp_validate_items_body body];validator_effect. Qed.
End QiZ.

Module Qa2F.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

 
Lemma Yd5Q mem mem' lo hi top f fs offset :
0<offset<88 -> offset<>8 -> offset<>32 -> hi<=dimword 64 ->
witness_chain mem lo hi top(f::fs) ->
(forall a,a<>(top+n2w offset)%w -> mem' a=mem a) ->
witness_chain mem' lo hi top(f::fs).
Proof.
intros Range Kind Cursor Bound(NZ & L & U & Fields & prev & Link & Rest)Same.
assert(At:forall i,i<88 -> w2n(top+n2w i)%w=w2n top+i)
by(intros i I;apply Yq;lia).
assert(Distinct:forall i,i<88 -> i<>offset -> (top+n2w i)%w<>(top+n2w offset)%w).
{ intros i I D E;apply(f_equal w2n)in E;rewrite !At in E by lia;lia. }
cbn[witness_chain];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- destruct f;cbn[YLn]in *;rewrite Same by(apply Distinct;lia);[exact Fields|].
rewrite(Same(top+n2w 32)%w)by(apply Distinct;lia);exact Fields.
- exists prev;split.
+ rewrite Same;[exact Link|intro E;apply(f_equal w2n)in E;rewrite At in E by lia;lia].
+ apply(YIZ fs mem mem' (w2n top+88));try assumption;try lia.
intros a H;apply Same;intros ->;rewrite At in H by lia;lia.
Qed.

Definition YbjT := match snd YmS with
| If _ _(If _(Dec _ _ _(DecCall _ _ _ _ tail))_) =>tail
| _=>panLang.Skip end.
Definition YbjS(descend:bool) : N := if descend then 1 else 0.

Theorem YbOm {F} descend(s t:state 64 F)root data size hash lo hi f fs free :
Ya s YbF root ->
FLOOKUP(locals s) (strlit "r")=Some(panSem.RStruct
[ValWord(n2w(YbjS descend));ValWord data;ValWord size;ValWord hash]) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(YbjT,s)=(None,t) ->
Ya t YbF root /\ Ya t Yhp(n2w(YbjS descend)) /\
(if descend then Ya t(strlit "cur_p")data /\ Ya t(strlit "cur_n")size
else Ya t(strlit "result")data) /\
globals t=globals s /\ witness_chain(memory t)lo hi root(f::fs) /\
Ynk free(f::fs) (YbjS descend)<Ynk free(f::fs)2.
Proof.
intros Top R Bound Chain E;unfold YbjT in E.
cbv[YmS snd QT.Yh Ast.guestFn__decode_witness_node_body body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite R in E.
destruct descend;cbn[YbjS]in *.
all: destruct(Ya3 _ _ _ _ E)as(u & Store & Assigns).
all: assert(Address:=Ybc s YbF root(n2w 80)Top);unfold increment,YbF in Address.
- assert(V:eval s(RField 3(Var Local(strlit "r")))=Some(ValWord hash))by(cbn[eval];rewrite R;reflexivity).
destruct(YbE _ _ _ _ _ _ Address V Store)as(_ & _ & Same).
destruct(Ybi _ _ _ _ Store)as[L G].
destruct(Ya3 _ _ _ _ Assigns)as(v & SetP & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & SetN & SetMode).
destruct(YcU _ _ _ _ SetP)as(p & P & ->).
cbn[eval]in P;rewrite L,R in P;injection P as <-.
destruct(YcU _ _ _ _ SetN)as(n & N0 & ->).
cbn[eval set_var set_locals locals]in N0;rewrite FLOOKUP_UPDATE,L,R in N0;injection N0 as <-.
destruct(YcU _ _ _ _ SetMode)as(m & [= <-] & ->).
unfold Ya,YbF,Yhp in *;cbn[set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first[assumption|reflexivity|match goal with |- _ /\ _ => split end];try assumption;try reflexivity;
try(eapply Yd5Q;[| | |exact Bound|exact Chain|exact Same];lia);
unfold Ynk;lia.
- destruct(YbE s _ _(Const(n2w 0))_(n2w 0)Address eq_refl Store)as(_ & _ & Same).
destruct(Ybi _ _ _ _ Store)as[L G].
destruct(Ya3 _ _ _ _ Assigns)as(v & SetResult & SetMode).
destruct(YcU _ _ _ _ SetResult)as(p & P & ->).
cbn[eval]in P;rewrite L,R in P;injection P as <-.
destruct(YcU _ _ _ _ SetMode)as(m & [= <-] & ->).
unfold Ya,YbF,Yhp in *;cbn[set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first[assumption|reflexivity|match goal with |- _ /\ _ => split end];try assumption;try reflexivity;
try(eapply Yd5Q;[| | |exact Bound|exact Chain|exact Same];lia);
unfold Ynk;lia.
Qed.
End Qa2F.

Module QauV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import asm.


Definition YalX := match snd YmS with
| If _ _(If _ _(If _ _(Dec _ _ _(Seq _(If _ _
(Dec _ _ _(Dec _ _ _(Seq _(Seq _ next)))))))))=> next
| _=>panLang.Skip end.

Lemma YcEP mem mem' root lo hi slot fs :
hi<=dimword 64 -> slot<15 -> witness_chain mem lo hi root(BranchFrame slot::fs) ->
mem' (root+n2w 32)%w=panSem.Word(n2w(slot+1)) ->
(forall x,x<>(root+n2w 32)%w -> mem' x=mem x) ->
witness_chain mem' lo hi root(BranchFrame(slot+1)::fs).
Proof.
intros Cap I(NZ & L & U & (_ & Kind & _) & prev & Link & Rest)Written Other.
assert(At:forall i,i<88 -> w2n(root+n2w i)%w=w2n root+i)
by(intros i LT;apply Yq;lia).
cbn[witness_chain YLn];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- split;[lia|split;[|exact Written]]. rewrite Other;[exact Kind|].
intro E;apply(f_equal w2n)in E;rewrite !At in E by lia;lia.
- exists prev;split.
+ rewrite Other;[exact Link|intro E;apply(f_equal w2n)in E;rewrite At in E by lia;lia].
+ apply(YIZ fs mem mem' (w2n root+88));auto;try lia.
intros a A;apply Other;intros ->;rewrite At in A by lia;lia.
Qed.

Theorem Yd9d {F} (s t:state 64 F)root lo hi slot fs free :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YalX,s)=(None,t) ->
Ya t YbF root /\ Ya t(strlit "slot") (n2w(slot+1)) /\
Ya t Yhp(n2w 2) /\ globals t=globals s /\
witness_chain(memory t)lo hi root(BranchFrame(slot+1)::fs) /\
Ynk free(BranchFrame(slot+1)::fs)2 < Ynk free(BranchFrame slot::fs)0.
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya3 _ _ _ _ Run)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false /\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya3 _ _ _ _ Test)as(v & Store & Assigns).
assert(TU:Ya u YbF root).
{ unfold u,Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybc u _ _(n2w 32)TU)as Addr;unfold increment,YbF in Addr.
destruct(YbE u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_ & W & Other).
pose proof(YcEP(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybi _ _ _ _ Store)as(L & G).
destruct(Ya3 _ _ _ _ Assigns)as(z & S & M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YMQ _ _ _ _ _ IV S)as ->.
destruct(YcU _ _ _ _ M)as(m & [= <-] & ->).
unfold Ya,Yhp,YbF in *;cbn[set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L;
repeat first[assumption|reflexivity|match goal with |- _ /\ _ => split end].
apply Yine,Small.
Qed.
End QauV.

Module Qak.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import SourceSemantics Parameters.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.
Definition Yfl key(offset:N) : exp 64 := Op Add[Var Global key;Const(n2w offset)].
Definition Ya7 key offset := panLang.Load One(Yfl key offset).
Lemma Ydy {F} (s:state 64 F)key p offset :
FLOOKUP(globals s)key=Some(ValWord p) -> eval s(Yfl key offset)=Some(ValWord(p+n2w offset)%w).
Proof. intro P;unfold Yfl;cbn[eval extra.OPT_MMAP];rewrite P.
change(Some(ValWord(p+(n2w offset+n2w 0))%w)=Some(ValWord(p+n2w offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YK6 {F} g eid arg tail(s t:state 64 F)value :
evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.
Lemma YcM {F} a e q(s t:state 64 F)v :
evaluate(Seq(Store a e)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(Store a e,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store a e,s))as[[r|]u]eqn:W;[injection E as -> ->;pose proof(Qf2.Yaod(Store a e)eq_refl _ _ _ W);contradiction|eauto].
Qed.
Lemma Yuk {F} (s t:state 64 F)a e : evaluate(Store a e,s)=(None,t) -> exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s a)as[[[x]|xs|n xs]|],(eval s e);try discriminate;eauto. Qed.

Theorem Y45 {F} (s t:state 64 F)ev before amount ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "amount")amount ->
eval s(Ya7(strlit "ev")64)=Some(ValWord before) ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists after,memory t(ev+n2w 64)%w=panSem.Word after /\ w2n after+w2n amount=w2n before.
Proof.
intros Ev Amt Gas E;unfold Yh in E;cbn[guestFn_charge_gas body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(gl & u & Loaded & Body & ->).
change(eval s(Ya7(strlit "ev")64)=Some gl)in Loaded;rewrite Gas in Loaded;injection Loaded as <-.
set(entry:=set_var(strlit "gl") (ValWord before)s)in *.
destruct(YK6 _ _ _ _ _ _ _ Body)as(Guard & Stores).
assert(G:Ya entry(strlit "gl")before /\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as[Bal Cost].
assert(Fits:w2n amount<=w2n before).
{ cbn[eval]in Guard;rewrite Bal,Cost in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n before) (w2n amount));[discriminate|assumption]. }
destruct(YcM _ _ _ _ _ _ Stores)as(x & Debit & Next).
assert(Diff:eval entry(Op Sub[Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(before-amount)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof(Ydy entry _ ev 64 Ev)as Slot.
destruct(YbE _ _ _ _ _ _ Slot Diff Debit)as(_ & Balance & _).
destruct(Ybi _ _ _ _ Debit)as(Loc & Globals).
destruct(YcM _ _ _ _ _ _ Next)as(y & Charge & Run).
destruct(Yuk _ _ _ _ Charge)as(val & Sum).
destruct(YDM _ _ _ _ Sum)as(left & right & _ & _ & ->).
assert(EvX:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Globals;exact Ev).
destruct(YbE _ _ _ _ _ _(Ydy x _ ev 184 EvX)Sum Charge)as(_ & _ & Other).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[injection Run as <- <-|discriminate Run].
exists(before-amount)%w;split.
- change(memory y(ev+n2w 64)%w=panSem.Word(before-amount)%w).
rewrite Other;[exact Balance|intro Eq;pose proof(proj1(Qa7.Ydg ev 64 184 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq)as Bad;discriminate Bad].
- rewrite word_sub_w2n by(apply WORD_LS;exact Fits);lia.
Qed.
End Qak.

Module QdhJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import asm.


Import Qa2F QauV Qfb Qak.

Import Qc7 Qaw QhP QaX Qbby QaC QQ QSS.

Lemma YkYb {F} (s t:state 64 F)q after finish top :
Ya s(strlit "rec")q -> Ya s(strlit "after")after ->
Ya s(strlit "end")finish -> Ya s YbF top ->
w2n q+24<=dimword 64 -> evaluate(Yc7L,s)=(None,t) ->
forall a,w2n a<w2n q \/ w2n q+24<=w2n a -> memory t a=memory s a.
Proof.
intros Q A Fin Top Room B.
destruct(Ya3 _ _ _ _ B)as(s1 & W0 & B1).
destruct(Ya3 _ _ _ _ B1)as(s2 & W8 & B2).
destruct(Ya3 _ _ _ _ B2)as(s3 & W16 & B3).
destruct(Ya3 _ _ _ _ B3)as(s4 & SetT & B4).
destruct(Ya3 _ _ _ _ B4)as(s5 & SetP & SetE).
destruct(Ybi _ _ _ _ W0)as[L1 _].
destruct(Ybi _ _ _ _ W8)as[L2 _].
assert(Q1:Ya s1(strlit "rec")q)by(unfold Ya;rewrite L1;exact Q).
assert(Q2:Ya s2(strlit "rec")q)by(unfold Ya;rewrite L2,L1;exact Q).
assert(F1:Ya s1(strlit "end")finish)by(unfold Ya;rewrite L1;exact Fin).
assert(T2:Ya s2 YbF top)by(unfold Ya;rewrite L2,L1;exact Top).
destruct(YbE s s1(local_word "rec") (local_word "after")_ _ Q A W0)as(_ & _ & M0).
destruct(YbE s1 s2 _(local_word "end")_ _(Ybc _ _ _(n2w 8)Q1)F1 W8)as(_ & _ & M8).
destruct(YbE s2 s3 _(local_word "top")_ _(Ybc _ _ _(n2w 16)Q2)T2 W16)as(_ & _ & M16).
destruct(YcU _ _ _ _ SetT)as(? & _ & ->).
destruct(YcU _ _ _ _ SetP)as(? & _ & ->).
destruct(YcU _ _ _ _ SetE)as(? & _ & ->).
intros a Outside;cbn[set_var set_locals memory].
rewrite M16,M8,M0;try reflexivity;intros ->;rewrite ?Yq in Outside by lia;lia.
Qed.

Theorem YlHx {F} (s t:state 64 F)hp fp ceiling after finish top :
mapped s -> Ya1c hp fp ceiling s ->
Ya s(strlit "after")after -> Ya s(strlit "end")finish -> Ya s YbF top ->
evaluate(Yaca,s)=(None,t) ->
Ya1c hp fp ceiling t /\ YabU s t(w2n fp) /\
forall a,ceiling<=w2n a -> memory t a=memory s a.
Proof.
intros M Arena A Fini Top E.
destruct(YgIQ _ _ _ _ _ M Arena E)as[Post Below];split;[exact Post|split;[exact Below|]].
destruct Arena as(sp & [Hp[Fp Sp]] & Order & Ceiling).
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change(Some[ValWord(n2w 24)]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Ye5q in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
assert(Narg:Ya entry(strlit "n") (n2w 24)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yya _ entry z ret(proj1 M)Narg B)as(old & low & Old & Lower & Above & Room & -> & Mem & Globals).
change(globals entry)with(globals s)in *;rewrite Sp in Old;injection Old as <-;rewrite Fp in Lower;injection Lower as <-.
specialize(Room ltac:(unfold YbK in Order;tauto));change(w2n(n2w 24:word 64))with 24 in Room.
set(q:=Ypx(n2w 24)sp)in *.
match type of U with evaluate(_,?st)=_=>set(start:=st)in U end.
assert(Pre:Ya start(strlit "rec")q /\ Ya start(strlit "after")after /\
Ya start(strlit "end")finish /\ Ya start YbF top).
{ unfold start,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pre as(Q & A' & F' & T').
pose proof(w2n_lt sp).
intros a X;change(memory u a=memory s a).
rewrite(YkYb start u q after finish top Q A' F' T' ltac:(lia)U a ltac:(right;lia)).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QdhJ.

Module QJW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import asm.


Import Qa2F QauV Qak.

Import Qaw QhP QaX Qbby QaC QQ QSS.

Import QN QT QdhJ QiZ Qb1j Qb1i Qb7P QbBS Qfb Qcv Qag QaFZ QvO Qc7 Qd3.
Import panProps.

Definition Yuy {F} (s t:state 64 F)ceiling :=
forall a,ceiling<=w2n a -> memory t a=memory s a.
Local Opaque evaluate Yi.

Lemma Yh8u {F} (s t:state 64 F)hp fp ceiling top finish :
mapped s -> Ya1c hp fp ceiling s ->
Ya s YbF top -> Ya s(strlit "end")finish ->
evaluate(Ycjc,s)=(None,t) -> Yuy s t ceiling.
Proof.
intros M Arena Top End E;rewrite YcL6 in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & sh & h & z & u & Args & Look & B & U & ->).
rewrite(proj1 M)in Look.
pose proof(YczJ _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as Keep.
unfold Yx in Keep;injection Keep as Mem G.
set(s1:=set_var(strlit "h")h(set_locals(locals s)z))in *.
destruct(YdH _ _ _ _ _ _ U)as(payload & v & Vp & V & ->).
set(s2:=set_var(strlit "payload")payload s1)in *.
destruct(YdH _ _ _ _ _ _ V)as(aval & y & Va & Y & ->).
destruct(YDM _ _ _ _ Va)as(a & bword & _ & _ & ->).
set(s3:=set_var(strlit "after") (ValWord(a+bword)%w)s2)in *.
assert(M3:mapped s3)by(eapply(YP _ _ _ _ B);exact M).
assert(A3:Ya1c hp fp ceiling s3).
{ destruct Arena as(sp & Ptr & Order & Cap);exists sp;split;[|auto].
change(YaL z hp fp sp);unfold YaL;rewrite G;exact Ptr. }
assert(Loc:Ya s3 YbF top /\ Ya s3(strlit "end")finish /\
Ya s3(strlit "after") (a+bword)%w).
{ unfold Ya,s3,s2,s1,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(T3 & F3 & After).
rewrite(evaluate_eqn YaU8)in Y;cbn[YaU8 evaluate_body]in Y.
destruct(eval s3 _)as[[[w]| | ]|];try discriminate Y.
intros x High;change(memory y x=memory s x).
destruct(negb _).
- destruct(YlHx s3 y hp fp ceiling _ _ _ M3 A3 After F3 T3 Y)as(_ & _ & H).
rewrite H by assumption;exact(f_equal(fun m=>m x)Mem).
- destruct(YcU _ _ _ _ Y)as(? & _ & ->);exact(f_equal(fun m=>m x)Mem).
Qed.

Lemma YlHs {F} (s t:state 64 F)hp fp ceiling base limit pos finish top floor ends :
mapped s -> Ya1c hp fp ceiling s -> YAq s base limit pos finish top floor ends ->
evaluate(snd YtU,s)=(None,t) -> Yuy s t ceiling.
Proof.
intros M A(P & End & Top & _)E;rewrite Ycds,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|];try discriminate E.
destruct(negb _).
- assert(R:@Y1L F YbcO)by(apply(Yf6 _ YgZ);reflexivity).
pose proof(R _ _ _(proj1 M)E)as Eq;unfold Yx in Eq;injection Eq as Mem G.
intros x _;now rewrite Mem.
- exact(Yh8u s t hp fp ceiling top finish M A Top End E).
Qed.

Theorem YlHw {F} (s t:state 64 F)hp fp ceiling base limit n :
mapped s -> Ya1c hp fp ceiling s -> YaXR base limit s n ->
evaluate(While(fst YtU) (snd YtU),s)=(None,t) -> Yuy s t ceiling.
Proof.
revert s t;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s t M Arena Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(fst YtU))as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Go;[|injection Run as <-;intros x _;reflexivity].
destruct Inv as[[Stop _]|(pos & finish & top & floor & ends & Live & ->)].
{ rewrite Ydd3 in G;cbn[eval local_word]in G;rewrite Stop in G;
change(Some(ValWord(n2w 0:word 64))=Some(ValWord w))in G;injection G as <-;discriminate Go. }
destruct(clock s=?0);[discriminate Run|].
destruct(evaluate(snd YtU,dec_clock s))as[[r|]u]eqn:E.
- destruct r;try discriminate Run.
+ exfalso;exact(break_free_sound(snd YtU)eq_refl(dec_clock s)u E).
+ exfalso;exact(YcP4(snd YtU)eq_refl(dec_clock s)u E).
- destruct(YeF5(dec_clock s)u base limit pos finish top floor ends M Live E)as(m & smaller & next).
assert(Eff:@Yazr F(snd YtU)).
{ cbv[YtU snd QT.Yh Ast.guestFn__rlp_validate_items_body body];validator_effect. }
assert(Start:region s(dec_clock s)hp fp ceiling)by(split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct(Eff _ _ _ _ _ _ _ Start E Logic.I)as(Mu & Au & Below).
pose proof(YlHs(dec_clock s)u hp fp ceiling base limit pos finish top floor ends M Arena Live E)as Prior.
intros x X;rewrite(IH _ smaller u t Mu Au next Run x X);exact(Prior x X).
Qed.
Lemma YiIU {F} p : falls_without_continue p=true ->
forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
induction p;intros ok st t vret E;try discriminate ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;exact(IHp ok _ _ vret B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- destruct(eval st e)as[[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct(mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U.
+ injection E as -> ->;exact(IHp1 A _ _ vret U).
+ exact(IHp2 B _ _ vret E).
- apply Bool.andb_true_iff in ok as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ vret E)|exact(IHp2 B _ _ vret E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:U;injection E as -> _;exact(IHp ok _ _ vret U).
Qed.

Lemma Yd42 {F} g p : falls_without_continue p=true ->
forall(s t:state 64 F)v,evaluate(While g p,s)<>(Some(panSem.Return v),t).
Proof.
intros Shape s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[r u]eqn:B.
assert(Small:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;lia).
destruct r as[r|];[destruct r|];try discriminate E;try exact(IH _ Small u eq_refl t v E).
injection E as -> ->;exact(YiIU p Shape _ _ _ B).
Qed.

Theorem YlHy {F} (s t:state 64 F)hp fp ceiling value :
mapped s -> Ya1c hp fp ceiling s ->
evaluate(QT.Yh Ast.guestFn__rlp_validate_items_body,s)=(Some(panSem.Return value),t) ->
Yuy s t ceiling.
Proof.
intros M Arena E;rewrite Ydd2 in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & u & [= <-] & B1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ B1)as(pos & v & P & B2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(finish & y & End & B3 & ->).
destruct(YDM _ _ _ _ End)as(base & len & Base & Len & ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as <-.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(one & z & [= <-] & Z & ->).
match type of Z with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(limit:=Yrd base(base+len)%w).
assert(off:Yrd base base=0)by(unfold Yrd;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:YaXR base limit entry(YaaF base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YAq,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn[evaluate_body]in Z;rewrite fix_clock_evaluate in Z.
destruct(evaluate(While(fst YtU) (snd YtU),entry))as[[r|]final]eqn:Loop.
- injection Z as -> ->;exfalso;exact(Yd42 _(snd YtU)eq_refl _ _ _ Loop).
- rewrite evaluate_eqn in Z;cbn[evaluate_body eval]in Z;destruct(_<=?_) ;[injection Z as _ <-|discriminate Z].
exact(YlHw entry final hp fp ceiling base limit _ M Arena ranked Loop).
Qed.
End QJW.

Module Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition normal_or_return(r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True | _=>False end.

Lemma YbI {F} f args(s t:state 64 F)r :
evaluate(Call(Some(None,None))f args,s)=(r,t) -> normal_or_return r ->
exists vs p ls rt v u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
r=None /\ t=set_locals(locals s)u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;
[destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[z|]u]eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
destruct(negb _);[intros[= <- <-];contradiction|intros[= <- <-]_;eauto 12].
Qed.

Definition YaxY eid key fn args : prog 64 :=
Seq(Call(Some(None,None))fn args) (Raise eid(Var Local key)).
Lemma YcyC {F} eid key fn args(s t:state 64 F)r :
evaluate(YaxY eid key fn args,s)=(r,t) -> normal_or_return r -> False.
Proof.
unfold YaxY;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s))as[[z|]u]eqn:E.
- intros[= <- <-]Good;destruct(YbI _ _ _ _ _ E Good)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval u(Var Local key));try(intros[= <- <-];contradiction).
destruct(_ && _)%bool;intros[= <- <-];contradiction.
Qed.

Lemma Ydmg {F} f args eid key fn cleanup(s t:state 64 F)r :
evaluate(Call(Some(None,Some(eid,(key,YaxY eid key fn cleanup))))f args,s)=(r,t) ->
normal_or_return r ->
exists vs p ls rt v u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
r=None /\ t=set_locals(locals s)u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;
[destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[z|]u]eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
- destruct(negb _);[intros[= <- <-];contradiction|intros[= <- <-]_;eauto 12].
- destruct(bool_decide _);[destruct(FLOOKUP _ _) |];try(intros[= <- <-];contradiction).
destruct(_ && _)%bool;[intros H G;exfalso;eapply YcyC;eassumption|intros[= <- <-];contradiction].
Qed.

Lemma Ydl {F} (p q:prog 64) (s t:state 64 F)v :
(forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(p,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros No E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:P;[injection E as -> ->;exfalso;exact(No _ _ _ P)|eauto].
Qed.
Lemma mark_lookup : FLOOKUP Yi(strlit "scratch_mark")=
Some([],(Yh guestFn_scratch_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma release_lookup : FLOOKUP Yi(strlit "scratch_release")=
Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma validate_lookup : FLOOKUP Yi(strlit "_rlp_validate_items_body")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma mark_result {F} pc ls rt(s t:state 64 F)sp v :
lookup_code Yi(strlit "scratch_mark") []=Some(pc,(ls,rt)) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord sp /\ t=empty_locals(set_locals ls(dec_clock s)).
Proof.
unfold lookup_code;rewrite mark_lookup;destruct(_ && _)%bool;[intros[= <- <- <-]P E|discriminate].
rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body eval set_locals dec_clock set_clock globals]in E;rewrite P in E.
destruct(_<=?_)eqn:Ok;[injection E as <- <-;auto|discriminate E].
Qed.
Lemma Yas6 {F} pc ls rt(s t:state 64 F)sp v :
lookup_code Yi(strlit "scratch_release") [ValWord sp]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s |+ (strlit "scratch_ptr",ValWord sp) /\ memory t=memory s.
Proof.
unfold lookup_code;rewrite release_lookup;destruct(_ && _)%bool;[intros[= <- <- <-]E|discriminate].
unfold Yh in E;cbn[guestFn_scratch_release body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E.
match type of E with context[eval ?entry ?ex]=>assert(V:eval entry ex=Some(ValWord sp))by(change(FLOOKUP(FEMPTY |+ (strlit "m",ValWord sp)) (strlit "m")=Some(ValWord sp));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_);[injection E as <- <-;auto|discriminate E].
Qed.

Lemma YoG {F} (s t:state 64 F)v :
evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return v),t) -> t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=?_);[intros[= _ <-];reflexivity|discriminate]. Qed.

Definition YdVC {F} (s t:state 64 F)hp fp sp :=
YaL t hp fp sp /\ YabU s t(w2n fp) /\ Yuy s t(w2n sp).

Theorem Yhms {F} (s t:state 64 F)hp fp sp v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
YdVC s t hp fp sp.
Proof.
intros M Ptr Ord E;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Endian & _).
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero & y & [= <-] & Body & ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in *;set(h:=handler)in * end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(Ydmg _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ No Body)as(middle & Hand & Tail).
destruct(Ydmg _ _ _ _ _ _ start middle _ Hand I)as(vs & body0 & ls0 & sh & result0 & parsed & A & L0 & Run & _ & ->).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,validate_lookup in L0;destruct(_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>set(input:=entry)in * end.
assert(Arena:Ya1c hp fp(w2n sp)input)by(exists sp;split;[exact Ptr|split;[exact Ord|lia]]).
assert(R:region s input hp fp(w2n sp))by(split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct(YlHp s input parsed hp fp _ _ R Run I)as(Mp & (temp & Pp & _ & _) & Lower).
pose proof(YlHy input parsed hp fp _ _ M Arena Run)as Upper.
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbI _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct(Ydl _ _ _ _ _ NoR Tail)as(released & Rel & Finish).
destruct(YbI _ _ _ _ _ Rel I)as(args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as <-.
cbn[set_locals code]in Look;rewrite(proj1 Mp)in Look.
destruct(Yas6 _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(YoG _ _ _ Finish)as Final. subst y.
unfold YdVC;split.
- change(YaL done0 hp fp sp);destruct Pp as(H & P & _);unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- split;[split;[exact Dom|split;[exact Endian|]]|];intros a Bound;change(memory done0 a=memory s a);rewrite Mem;[apply(proj2(proj2 Lower))|apply Upper];exact Bound.
Qed.
End Qav.

Module QsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Definition framed {F} (orig s:state 64 F)hp fp sp :=
mapped s /\ YbK hp fp sp /\ YdVC orig s hp fp sp.
Definition YavP {F} (p:prog 64) := forall(orig s t:state 64 F)hp fp sp r,
framed orig s hp fp sp -> evaluate(p,s)=(r,t) -> successful r -> framed orig t hp fp sp.
Definition frame_call {F} f := forall(args:list(panSem.v 64))b ls rt,lookup_code Yi f args=Some(b,(ls,rt)) ->
forall(orig s t:state 64 F)hp fp sp v,framed orig s hp fp sp ->
evaluate(b,s)=(Some(panSem.Return v),t) -> framed orig t hp fp sp.

Lemma YbZt {F} p : @Y1L F p -> @YavP F p.
Proof.
intros Read orig s t hp fp sp r(M & Ord & Ptr & Low & Hi)E ok.
pose proof(Read s t r(proj1 M)E)as D;unfold Yx in D;injection D as Mem G.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Be & _).
split;[exact(YP _ _ _ _ E M)|split;[exact Ord|]].
split;[unfold YaL;rewrite G;exact Ptr|split].
- apply(YdQP _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a A;rewrite Mem;exact(Hi a A).
Qed.
Lemma YeuN {F} f : @Y8A F f -> @frame_call F f.
Proof. intros C args b ls rt L orig s t hp fp sp v Pre E;exact(YbZt _(C _ _ _ _ L)_ _ _ _ _ _ _ Pre E I). Qed.

Lemma Yhmw {F} : @frame_call F(strlit "rlp_validate_items").
Proof.
assert(Lookup:FLOOKUP Yi(strlit "rlp_validate_items")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
intros args b ls rt L orig s t hp fp sp v(M & Ord & Ptr & Low & High)E.
unfold lookup_code in L;rewrite Lookup in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
destruct(Yhms s t hp fp sp v M Ptr Ord E)as(Post & Low' & High').
split;[exact(YP _ _ _ _ E M)|split;[exact Ord|]].
split;[exact Post|split;[exact(YdQP _ _ _ _ Low Low')|]].
intros a A;rewrite High',High by exact A;reflexivity.
Qed.
Lemma Ydwu {F} p q : @YavP F p -> @YavP F q -> @YavP F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as <- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma Ydwi {F} g p q : @YavP F p -> @YavP F q -> @YavP F(If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as <- <-;contradiction];destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Ydwf {F} key shape e p : @YavP F p -> @YavP F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma Yeuw {F} key shape fn args p :
@frame_call F fn -> @YavP F p -> @YavP F(DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:A;injection E as <- <-.
pose proof(Read _ _ _ _ L orig(set_locals ls(dec_clock s))z hp fp cap _ Pre B)as Post.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Post A ok)end.
Qed.
Lemma YeuW {F} g p : @YavP F p -> @YavP F(While g p).
Proof.
intros P orig s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[|injection E as <- <-;exact Pre].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[o u]eqn:A;pose proof(evaluate_clock _ _ _ _ A)as spent;cbn[clock dec_clock set_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all: first[injection E as <- <-;exact(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)|apply(IH(clock u)ltac:(lia)u eq_refl t hp fp cap r(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)E ok)].
Qed.
Lemma YiQk {F} fn args : @frame_call F fn ->
@YavP F(Call(Some(None,None))fn args).
Proof.
intros C orig s t hp fp sp r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[injection E as <- <-;contradiction|injection E as <- <-].
exact(C _ _ _ _ L orig(set_locals ls(dec_clock s))u hp fp sp _ Pre B).
Qed.
Lemma YajG {F} f args b rt :
FLOOKUP Yi f=Some(args,(b,rt)) -> @YavP F b -> @frame_call F f.
Proof.
intros L P vs pc ls sh;unfold lookup_code;rewrite L;destruct(_ && _)%bool;[intros[= <- <- <-]|discriminate].
intros;eapply P;[eassumption|eassumption|exact I].
Qed.

Ltac rlp_frame_effect callee :=
first[apply YbZt;apply(Yf6 _ Yc6S);reflexivity
|apply YiQk;exact callee
|apply Ydwf;rlp_frame_effect callee
|apply Ydwu;rlp_frame_effect callee
|apply Ydwi;rlp_frame_effect callee
|apply Yeuw;[first[exact callee|apply YeuN;exact YczJ|apply YeuN;apply Yc6S;reflexivity]|rlp_frame_effect callee]
|apply YeuW;rlp_frame_effect callee].
Lemma Ygdr {F} : @frame_call F(strlit "rlp_item_total").
Proof.
apply(YajG _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item_total)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_item_total body];rlp_frame_effect(@Yhmw F).
Qed.
Lemma YeFR {F} : @frame_call F(strlit "rlp_list_count").
Proof.
apply(YajG _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_count)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_list_count body];rlp_frame_effect(@Ygdr F).
Qed.
Theorem YXO {F} : @frame_call F(strlit "rlp_item").
Proof.
apply(YajG _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item) (Comb[One;One;One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_item body];rlp_frame_effect(@YeFR F).
Qed.

Corollary YeCb {F} (args:list(panSem.v 64))b ls rt(s t:state 64 F)hp fp sp hi top fs v :
lookup_code Yi(strlit "rlp_item")args=Some(b,(ls,rt)) ->
mapped s -> YaL s hp fp sp -> YbK hp fp sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi top fs ->
evaluate(b,s)=(Some(panSem.Return v),t) ->
YdVC s t hp fp sp /\ witness_chain(memory t) (w2n sp)hi top fs.
Proof.
intros L M P O Bound Chain E.
assert(Pre:framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YXO _ _ _ _ L s s t hp fp sp v Pre E)as(_ & _ & Keep).
split;[exact Keep|eapply YIZ;[apply N.le_refl|exact Bound| |exact Chain]].
intros a[Low _];exact((proj2(proj2 Keep))a Low).
Qed.
End QsL.

Module QbmE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import QawX.
Definition Ydvv key : prog 64 :=
Seq(YbxT YbF 0) (Assign Local(strlit "result") (Var Local key)).

Fixpoint find_finish(p:prog 64) (key:mlstring) : option(prog 64) :=
match p with
| Seq(Assign Local dst(panLang.Load One(Op asm.Add[Var Local base;Const offset])))
(Assign Local result(Var Local src)) =>
if decide(src=key)then Some p else None
| Seq a b | If _ a b => match find_finish a key with Some q=>Some q | None=>find_finish b key end
| Dec _ _ _ tail | DecCall _ _ _ _ tail => find_finish tail key
| _=>None end.



Lemma YiLI {F} key(s t:state 64 F)root node lo hi f fs free :
key<>YbF -> Ya s key node -> Ya s YbF root ->
Ya s Yhp(n2w 0) -> hi<=dimword 64 ->
witness_chain(memory s)lo hi root(f::fs) ->
evaluate(Ydvv key,s)=(None,t) ->
exists prev,Ya t YbF prev /\ Ya t(strlit "result")node /\
Ya t Yhp(n2w 0) /\ globals t=globals s /\ memory t=memory s /\
witness_chain(memory t)lo hi prev fs /\
Ynk free fs 0<Ynk free(f::fs)0.
Proof.
intros Diff Node Top Mode Bound(NZ & L & U & Fields & prev & Link & Rest)Run.
destruct(Ya3 _ _ _ _ Run)as(u & Read & Save).
assert(Slot:memory s(root+n2w 0)%w=Word prev)by(rewrite(proj1 WORD_ADD_0);exact Link).
pose proof(Yc57 s u YbF 0 root prev Top Slot Read)as ->.
assert(Current:Ya(set_var YbF(ValWord prev)s)key node).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(YMQ _ _ _ _ _ Current Save)as ->.
exists prev;unfold Ya,YbF,Yhp in *;cbn[set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE;repeat first[assumption|reflexivity|match goal with |- _ /\ _ => split end].
- apply(YIZ fs(memory s) (memory s) (w2n root+88));auto;lia.
- apply YfM2.
Qed.
End QbmE.

Module QbcQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import QawX.
Import QbmE.

Definition Ydom key dst src : prog 64 :=
Store(increment key(n2w dst)) (panLang.Load One(increment YbF(n2w src))).
Definition YbeL key :=
Seq(Ydom key 8 48)
(Seq(Ydom key 16 56) (Ydvv key)).

 
Fixpoint find_node_fields(p:prog 64)key : option(prog 64) :=
match p with
| Seq(Store(Op asm.Add[Var Local dst;Const _])_) (Seq(Store _ _) (Seq(Assign _ _ _) (Assign _ _ _))) =>
if decide(dst=key)then Some p else None
| Seq a b | If _ a b=>match find_node_fields a key with Some q=>Some q|None=>find_node_fields b key end
| Dec _ _ _ q | DecCall _ _ _ _ q=>find_node_fields q key
| _=>None end.



Lemma Ybc3 {F} key dst src(s t:state 64 F)node root :
Ya s key node -> Ya s YbF root -> evaluate(Ydom key dst src,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
memory t(node+n2w dst)%w=memory s(root+n2w src)%w /\
forall x,x<>(node+n2w dst)%w -> memory t x=memory s x.
Proof.
intros Node Root E;destruct(Ybi _ _ _ _ E)as(L & G).
unfold Ydom in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
rewrite(Ybc _ _ _ _ Node),(Ybc _ _ _ _ Root)in E.
cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec(pred_set.IN(root+n2w src)%w(memaddrs s)));[|discriminate E].
destruct(is_wf_shape(structs s)One);[|discriminate E].
cbn[flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN(node+n2w dst)%w(memaddrs s)));[|discriminate E].
injection E as <-;cbn[memory set_memory].
split;[exact L|split;[exact G|split]].
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
- intros x D;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Theorem YfYo {F} key(s t:state 64 F)root node lo hi f fs free :
key<>YbF -> Ya s key node -> Ya s YbF root -> Ya s Yhp(n2w 0) ->
w2n node+24<=lo -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(YbeL key,s)=(None,t) ->
exists prev,Ya t YbF prev /\ Ya t(strlit "result")node /\
Ya t Yhp(n2w 0) /\ globals t=globals s /\
witness_chain(memory t)lo hi prev fs /\
Ynk free fs 0<Ynk free(f::fs)0.
Proof.
intros Diff N T M Room Bound Chain Run.
destruct(Ya3 _ _ _ _ Run)as(u & First & Tail).
destruct(Ya3 _ _ _ _ Tail)as(v & Second & Pop).
destruct(Ybc3 key 8 48 s u node root N T First)as(L1 & G1 & W1 & O1).
assert(U:forall key w,Ya s key w -> Ya u key w)by(intros a w;unfold Ya;rewrite L1;auto).
destruct(Ybc3 key 16 56 u v node root(U _ _ N) (U _ _ T)Second)as(L2 & G2 & W2 & O2).
assert(V:forall key w,Ya s key w -> Ya v key w)by(intros a w;unfold Ya;rewrite L2,L1;auto).
assert(Valid:lo<=hi)by(destruct Chain as(_ & A & B & _);lia).
assert(CV:witness_chain(memory v)lo hi root(f::fs)).
{ apply(YIZ _(memory s)_ lo);try assumption;try lia.
intros x A;rewrite O2,O1;try reflexivity;intros ->;rewrite Yq in A by lia;lia. }
destruct(YiLI key v t root node lo hi f fs free Diff(V _ _ N)
(V _ _ T) (V _ _ M)Bound CV Pop)as(prev & Top & Result & Mode & G & Mem & C & Decreased).
exists prev;rewrite G2,G1 in G;auto 8.
Qed.
End QbcQ.

Module QiC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import asm.


Import Qa2F QauV Qfb Qak QaC Qa7.

Definition YbDc := match snd YmS with
| If _ _(If _ _(If _ _(Dec _ _ _(Seq _(If _ _
(Dec _ _ _(Dec _ _ _ updates)))))))=>updates
| _=>panLang.Skip end.

Definition child_address : exp 64 := Op Add[Var Local(strlit "br");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]].

Lemma Ybcy {F} (s:state 64 F)br slot :
Ya s(strlit "br")br -> Ya s(strlit "i") (n2w slot) ->
eval s child_address=Some(ValWord(br+n2w(32+slot*8))%w).
Proof.
intros Br I;unfold child_address;cbn[eval extra.OPT_MMAP];rewrite Br,I.
change(Some(ValWord(br+(n2w 32+((n2w slot*n2w 8)+n2w 0)))%w)=Some(ValWord(br+n2w(32+slot*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Lemma Ycdo {F} (s t:state 64 F)root lo hi f fs guard :
Ya s YbF root -> hi<=dimword 64 ->
witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\ witness_chain(memory t)lo hi root(f::fs).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(v & Val).
destruct(YDM _ _ _ _ Val)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Run)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Run)as[L G];split;[exact L|split;[exact G|]].
apply(Yd5Q(memory s) (memory t)lo hi root f fs 40);try assumption;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.

Theorem YhPq {F} (s t:state 64 F)br root rv lo hi slot fs free :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
Ya s(strlit "br")br -> Ya s(strlit "result")rv ->
w2n br+176<=lo -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YbDc,s)=(None,t) ->
Ya t YbF root /\ Ya t(strlit "slot") (n2w(slot+1)) /\
Ya t Yhp(n2w 2) /\ globals t=globals s /\
witness_chain(memory t)lo hi root(BranchFrame(slot+1)::fs) /\
Ynk free(BranchFrame(slot+1)::fs)2 < Ynk free(BranchFrame slot::fs)0.
Proof.
intros Small Top Idx Br Rv Room Cap Chain Run.
destruct(Ya3 _ _ _ _ Run)as(u & Child & Tail).
destruct(Ya3 _ _ _ _ Tail)as(v & Occupancy & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _
(Ybcy _ _ _ Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as(L & G).
assert(ChainU:witness_chain(memory u)lo hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_ lo);try assumption;try lia.
intros a A;apply Other;intros ->;rewrite Yq in A by lia;lia. }
assert(TopU:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
destruct(Ycdo u v root lo hi _ _ _ TopU Cap ChainU Occupancy)as(Lv & Gv & ChainV).
assert(TopV:Ya v YbF root)by(unfold Ya;rewrite Lv,L;exact Top).
assert(IdxV:Ya v(strlit "i") (n2w slot))by(unfold Ya;rewrite Lv,L;exact Idx).
destruct(Yd9d v t root lo hi slot fs free Small TopV IdxV Cap ChainV Cursor)
as(T & S & M & FinalG & C & Rank).
rewrite Gv,G in FinalG;auto 8.
Qed.

Lemma YdAC {F} (s t:state 64 F)q br arr p n v :
Ya s(strlit "rec2")q -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Y3p(strlit "rec2"),s)=(Some(panSem.Return v),t) ->
memory t(q+n2w 16)%w=Word br.
Proof.
intros Q B A P Narg E.
pose proof(YcJO _ _ _ _ _ _ Q B A P Narg)as Trace.
destruct(Yah4 s s t _ _ _ _ v eq_refl Trace E)as(_ & _ & M).
rewrite M,YSp;[reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Lemma YPb {F} (s:state 64 F)root offset w v :
Ya s YbF root -> memory s(root+n2w offset)%w=Word w ->
eval s(panLang.Load One(increment YbF(n2w offset)))=Some v -> v=ValWord w.
Proof.
intros Top M E;cbn[eval]in E;rewrite(Ybc _ _ _ _ Top)in E;
cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _) ;[rewrite M in E;now injection E|discriminate E].
Qed.

Definition Yax4 := Dec(strlit "br")One(panLang.Load One(increment YbF(n2w 16)))
(Dec(strlit "i")One(panLang.Load One(increment YbF(n2w 32)))YbDc).



Theorem YkMb {F} (s t:state 64 F)br root rv lo hi slot fs free :
slot<15 -> Ya s YbF root -> Ya s(strlit "result")rv ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=lo -> hi<=dimword 64 ->
witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(Yax4,s)=(None,t) ->
Ya t YbF root /\ Ya t(strlit "slot") (n2w(slot+1)) /\
Ya t Yhp(n2w 2) /\ globals t=globals s /\
witness_chain(memory t)lo hi root(BranchFrame(slot+1)::fs) /\
Ynk free(BranchFrame(slot+1)::fs)2 < Ynk free(BranchFrame slot::fs)0.
Proof.
intros Small Top Result Br Room Cap Chain E.
destruct(YdH _ _ _ _ _ _ E)as(v & u & V & Body & ->).
rewrite(YPb _ _ _ _ _ Top Br V)in Body.
set(entry:=set_var(strlit "br") (ValWord br)s)in Body.
destruct(YdH _ _ _ _ _ _ Body)as(idx & z & I & Updates & ->).
assert(TopE:Ya entry YbF root).
{ unfold entry,Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
destruct Chain as(nz & low & up & [bound[kind cursor]] & rest).
pose proof(YPb entry root 32 _ _ TopE cursor I)as ->.
set(start:=set_var(strlit "i") (ValWord(n2w slot))entry)in Updates.
assert(Ready:Ya start YbF root /\ Ya start(strlit "i") (n2w slot) /\
Ya start(strlit "br")br /\ Ya start(strlit "result")rv).
{ unfold start,entry,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ready as(T & Id & B & R).
destruct(YhPq start z br root rv lo hi slot fs free Small T Id B R Room Cap
(conj nz(conj low(conj up(conj(conj bound(conj kind cursor))rest))))Updates)
as(FinalTop & Slot & Mode & G & C & Smaller).
repeat first[assumption|split|apply YcI;[discriminate|]].
Qed.
End QiC.

Module Q1f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Q8D Q51 Qfx QU QZ QaF QaJ QaY QbN.
Open Scope N_scope.

Import QawX.
Import QbmE.

Import QbcQ QauV QiC Q75 QN Qak.
Import panProps.
Definition Yafg:=strlit "bv".
Definition Ya6I:=strlit "occ".
Definition Yw6:=strlit "br".

 
Record branch_value_effect {F} (s t:state 64 F) (node:word 64) : Prop := {
Yd3X:forall k,k<>Ya6I -> FLOOKUP(locals t)k=FLOOKUP(locals s)k;
value_globals:globals t=globals s;
value_memory:forall x,w2n node+176<=w2n x -> memory t x=memory s x
}.
Lemma YlHG {F} (s:state 64 F)node : branch_value_effect s s node.
Proof. constructor;auto. Qed.
Lemma Yd3U {F} (s u t:state 64 F)node :
branch_value_effect s u node -> branch_value_effect u t node -> branch_value_effect s t node.
Proof. intros[L G M] [L' G' M'];constructor;intros;congruence || (rewrite L',L by assumption;reflexivity) ||
(rewrite M',M by assumption;reflexivity). Qed.

Definition Yaz2 {F} (s:state 64 F)node ptr len tag total :=
Ya s Yw6 node /\ FLOOKUP(locals s)Yafg=Some(panSem.RStruct
[tag;ValWord ptr;ValWord len;total]).
Lemma YcEX {F} (s t:state 64 F)node ptr len tag total :
branch_value_effect s t node -> Yaz2 s node ptr len tag total -> Yaz2 t node ptr len tag total.
Proof.
intros[L G M] [B V];split;unfold Ya;rewrite L by discriminate;assumption.
Qed.

Inductive value_prefix : prog 64 -> Prop :=
| value_prefix_skip : value_prefix panLang.Skip
| value_prefix_assign e : value_prefix(Assign Local Ya6I e)
| value_prefix_store offset field : offset<176 -> (field=1 \/ field=2) ->
value_prefix(Store(increment Yw6(n2w offset)) (RField field(Var Local Yafg)))
| value_prefix_seq a b : value_prefix a -> value_prefix b -> value_prefix(Seq a b)
| value_prefix_if g a b : value_prefix a -> value_prefix b -> value_prefix(If g a b).

Lemma value_prefix_sound {F} p(shape:value_prefix p) : forall(s t:state 64 F)node ptr len tag total,
w2n node+176<=dimword 64 -> Yaz2 s node ptr len tag total ->
evaluate(p,s)=(None,t) -> branch_value_effect s t node.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as <-;apply YlHG.
- destruct(YcU _ _ _ _ E)as(v & _ & ->);constructor;try reflexivity.
intros k diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct bind as(B & V).
assert(W:exists w,eval s(RField field(Var Local Yafg))=Some(ValWord w)).
{ destruct H0 as[->| ->];cbn[eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as[w W];destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ B)W E)as(_ & _ & Same).
destruct(Ybi _ _ _ _ E)as(L & G);constructor;[now rewrite L|exact G|].
intros x X;apply Same;intros ->;rewrite Yq in X by lia;lia.
- destruct(Ya3 _ _ _ _ E)as(u & A & B);pose proof(IHshape1 s u _ _ _ _ _ fit bind A)as first.
eapply Yd3U;[exact first|eapply IHshape2;[exact fit|eapply YcEX;[exact first|exact bind]|exact B]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E.
destruct(negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Definition YbtG := match YalX with
| Seq _(If _ _(Dec _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))))=>p
| _=>panLang.Skip end.
Lemma YcSe : value_prefix YbtG.
Proof.
unfold YbtG,YalX;cbv[YmS snd QT.Yh Ast.guestFn__decode_witness_node_body body].
apply value_prefix_if;[apply value_prefix_seq;[apply(value_prefix_store 160 1)|apply value_prefix_seq;
[apply(value_prefix_store 168 2)|apply value_prefix_if]]|];try apply value_prefix_skip;try apply value_prefix_assign;lia.
Qed.

Lemma mpt_fail_lookup : FLOOKUP Yi(strlit "mpt_fail")=
Some([(strlit "code",One)],(QT.Yh Ast.guestFn_mpt_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YMq {F} g args(s t:state 64 F) : code s=Yi ->
evaluate(If g(Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip,s)=(None,t) -> t=s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite evaluate_eqn in E;now injection E].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct(_ && _)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate _)as[[r|]z]eqn:B;[destruct r|];try discriminate E.
exfalso;eapply Yc3x;exact B.
Qed.

Definition YbtF := match YalX with
| Seq _(If _ _(Dec _ _ _(DecCall _ _ _ _ tail)))=>tail | _=>panLang.Skip end.

Theorem YiK7 {F} (s t:state 64 F)br root lo hi fs free ptr len tag total :
code s=Yi -> Ya s YbF root -> Ya s Yhp(n2w 0) ->
Yaz2 s br ptr len tag total -> w2n br+176<=lo -> hi<=dimword 64 ->
witness_chain(memory s)lo hi root(BranchFrame 15::fs) ->
evaluate(YbtF,s)=(None,t) ->
exists parent,Ya t YbF parent /\ Ya t(strlit "result")br /\
Ya t Yhp(n2w 0) /\ globals t=globals s /\ witness_chain(memory t)lo hi parent fs /\
Ynk free fs 0<Ynk free(BranchFrame 15::fs)0.
Proof.
intros Code Top Mode Bind Room Cap Chain E.
destruct(QaC.YdH _ _ _ _ _ _ E)as(occ & z & Read & Body & ->).
set(start:=set_var Ya6I occ s)in *.
destruct(Ya3 _ _ _ _ Body)as(u & Update & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Guard & Save).
assert(Le:lo<=hi)by(destruct Chain as(_ & A & B & _);lia).
assert(Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(B':Yaz2 start br ptr len tag total)by(apply(YcEX s start);assumption).
pose proof(value_prefix_sound YbtG YcSe start u br ptr len tag total ltac:(lia)B' Update)as Effect.
pose proof(Yd3U s start u br Tmp Effect)as[L G Other].
assert(CodeU:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof(YMq _ _ u v CodeU Guard)as ->.
assert(Copy:witness_chain(memory u)lo hi root(BranchFrame 15::fs)).
{ apply(YIZ _(memory s)_ lo);try assumption;try lia;intros a A;apply Other;lia. }
assert(Key:forall name w,name<>Ya6I -> Ya s name w -> Ya u name w).
{ intros name w D;unfold Ya;rewrite L by exact D;auto. }
destruct(YfYo Yw6 u z root br lo hi(BranchFrame 15)fs free
ltac:(discriminate) (Key Yw6 br ltac:(discriminate) (proj1 Bind)) (Key YbF root ltac:(discriminate)Top)
(Key Yhp(n2w 0)ltac:(discriminate)Mode)ltac:(lia)Cap Copy Save)
as(prev & T & R & M & Gz & Tail & Decrease).
exists prev;rewrite G in Gz.
repeat first[assumption|split|apply QaC.YcI;[discriminate|]].
Qed.
End Q1f.

Module QalL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Lemma YaRj {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)value :
lookup_code Yi(strlit "rlp_item")args=Some(pc,(ls,rt)) ->
code s=Yi -> evaluate(pc,s)=(Some(panSem.Return value),t) ->
exists tag ptr len total:word 64,value=panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total].
Proof.
intros L C E. unfold lookup_code in L. rewrite item_lookup in L. destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof E as B. unfold Yh in B. cbn[guestFn_rlp_item body]in B.
destruct(YhzA _ _ _ _ _ _ C B)as(Guard & Next).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(byte0 & u & Read & _).
cbn[eval]in Guard,Read.
destruct(FLOOKUP(locals s) (strlit "len"))as[[[len]| | ]|]eqn:L;try discriminate Guard.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[p]| | ]|]eqn:P;try discriminate Read.
destruct(Ygdq s p len C P L _ _ E)as(h & n & tag & -> & _).
eauto 8.
Qed.

Definition Ybgz := match YalX with Seq _(If _ _ p)=>p | _=>panLang.Skip end.
Theorem Yjoh {F} (s t:state 64 F)hp fp sp hi br root fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s Yw6 br -> Ya s YbF root -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(Ybgz,s)=(None,t) ->
exists parent,Ya t YbF parent /\ Ya t(strlit "result")br /\
Ya t Yhp(n2w 0) /\ YaL t hp fp sp /\
witness_chain(memory t) (w2n sp)hi parent fs /\
Ynk free fs 0<Ynk free(BranchFrame 15::fs)0.
Proof.
intros M P O Br T Mode Room Bound Chain E.
destruct(YdH _ _ _ _ _ _ E)as(arr & u & Read & B & ->).
set(start:=set_var(strlit "arr2")arr s)in *.
destruct(Yhj _ _ _ _ _ _ _ B)as(args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "rlp_item")args=Some(pc,(ls,rt)))in L;rewrite C in L.
set(entry:=set_locals ls(dec_clock start))in *.
destruct(YaRj _ _ _ _ entry z _ L C Run)as(tag & ptr & len & total & ->).
destruct(YeCb _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run)as((Ptrs & _ & _) & Frames).
set(after:=set_var Yafg(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals(locals start)z))in *.
assert(Local:forall key w,key<>Yafg -> key<>strlit "arr2" -> Ya s key w -> Ya after key w).
{ intros key w D D' H;unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Bind:Yaz2 after br ptr len(ValWord tag) (ValWord total)).
{ split;[exact(Local Yw6 br ltac:(discriminate)ltac:(discriminate)Br)|unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert(Cz:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
change(evaluate(YbtF,after)=(None,y))in Rest.
destruct(YiK7 after y br root(w2n sp)hi fs free ptr len _ _ Cz
(Local YbF root ltac:(discriminate)ltac:(discriminate)T) (Local Yhp(n2w 0)ltac:(discriminate)ltac:(discriminate)Mode)
Bind Room Bound Frames Rest)as(parent & Top & Res & Mode' & Globals & Final & Dec).
exists parent;assert(PtrY:YaL y hp fp sp)by(unfold YaL;rewrite Globals;exact Ptrs).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Top]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Res]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Mode']] |].
split;[exact PtrY|split;assumption].
Qed.
End QalL.

Module QaD0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Lemma YjrN {F} : @Y1L F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity. Qed.
Ltac lookup_frame_leaf :=
first[apply YbZt;apply(Yf6 _ YgZ);reflexivity
|apply YbZt;exact YjrN
|apply Ydwf;lookup_frame_leaf|apply Ydwu;lookup_frame_leaf
|apply Ydwi;lookup_frame_leaf|apply YeuW;lookup_frame_leaf].
Lemma YiKz {F} : @frame_call F(strlit "htab_find_leaf").
Proof.
apply(YajG _[(strlit "t",One);(strlit "key",One)] (Yh guestFn_htab_find_leaf)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_htab_find_leaf body];lookup_frame_leaf.
Qed.
Lemma Yb3C {F} : @frame_call F(strlit "memeq").
Proof.
apply(YajG _[(strlit "a",One);(strlit "b",One);(strlit "n",One)] (Yh guestFn_memeq)One).
- vm_compute;reflexivity.
- apply YbZt;apply(Yf6 _ YgZ);reflexivity.
Qed.
Ltac lookup_frame_calls callee :=
first[lookup_frame_leaf
|apply Yeuw;[first[exact callee|exact Yb3C]|lookup_frame_calls callee]
|apply Ydwf;lookup_frame_calls callee|apply Ydwu;lookup_frame_calls callee
|apply Ydwi;lookup_frame_calls callee].
Lemma YiVP {F} : @frame_call F(strlit "htab_get").
Proof.
apply(YajG _[(strlit "t",One);(strlit "key",One)] (Yh guestFn_htab_get) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_htab_get body];lookup_frame_calls(@YiKz F).
Qed.
Theorem Ya3v {F} : @frame_call F(strlit "nodedb_lookup").
Proof.
apply(YajG _[(strlit "db",One);(strlit "hash",One)] (Yh guestFn_nodedb_lookup) (Comb[One;One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_nodedb_lookup body];lookup_frame_calls(@YiVP F).
Qed.
End QaD0.

Module QbvE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Definition YeR3 {F} (t:state 64 F)hp fp sp hi br fs :=
exists parent,Ya t YbF parent /\ Ya t(strlit "result")br /\
Ya t Yhp(n2w 0) /\ YaL t hp fp sp /\ witness_chain(memory t) (w2n sp)hi parent fs.

Lemma YhyP {F} (s t:state 64 F)hp fp sp hi br root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w 15) ->
Ya s Yw6 br -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YalX,s)=(None,t) -> YeR3 t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya3 _ _ _ _ E)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(Ybgz,start)=(None,t))in Test.
assert(Words:Ya start YbF root /\ Ya start Yw6 br /\ Ya start Yhp(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].
destruct(Yjoh start t hp fp sp hi br root fs 0 M P O B T Md Room Cap Chain Test)
as(parent & H & R & Q & Ptr & Ch & _);exists parent;auto 6.
Qed.

Lemma YiKo {F} (s t:state 64 F)hp fp sp hi br root rv fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w 15) ->
Ya s Yw6 br -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YbDc,s)=(None,t) -> YeR3 t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Rv Mode Room Cap Chain E.
destruct(Ya3 _ _ _ _ E)as(u & Child & Tail).
destruct(Ya3 _ _ _ _ Tail)as(v & Occupancy & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _
(Ybcy s br 15 Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as[L G].
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame 15::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a A;apply Other;intros ->;rewrite Yq in A by lia;lia. }
assert(Tu:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
destruct(Ycdo u v root(w2n sp)hi _ _ _ Tu Cap Cu Occupancy)as(Lv & Gv & Cv).
apply(YhyP v t hp fp sp hi br root fs);try assumption.
{ eapply YP;[exact Occupancy|eapply YP;[exact Child|exact M]]. }
{ unfold YaL;rewrite Gv,G;exact P. }
all: unfold Ya;rewrite Lv,L;assumption.
Qed.

Lemma YiKn {F} (s t:state 64 F)hp fp sp hi br root rv fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(Yax4,s)=(None,t) -> YeR3 t hp fp sp hi br fs.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdH _ _ _ _ _ _ E)as(b & u & Loaded & B & ->).
rewrite(YPb _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdH _ _ _ _ _ _ B)as(i & v & Read & Updates & ->).
assert(T:Ya start YbF root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YPb start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w 15))start)in Updates.
assert(Words:Ya entry YbF root /\ Ya entry(strlit "i") (n2w 15) /\
Ya entry Yw6 br /\ Ya entry(strlit "result")rv /\ Ya entry Yhp(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as(T' & I & Br & R & Md).
destruct(YiKo entry v hp fp sp hi br root rv fs M P O T' I Br R Md Room Cap Chain Updates)
as(parent & Top' & Result & Mode' & Ptr & Ch).
exists parent;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Top']]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Result]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Mode']]|].
split;assumption.
Qed.

Theorem YdSB {F} (s t:state 64 F)hp fp sp hi br root rv slot fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(Yax4,s)=(None,t) ->
exists top frames mode,Ya t YbF top /\ Ya t Yhp(n2w mode) /\
YaL t hp fp sp /\ witness_chain(memory t) (w2n sp)hi top frames /\
Ynk free frames mode<Ynk free(BranchFrame slot::fs)0 /\
((slot<15 /\ Ya t(strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs /\ mode=2) \/
(slot=15 /\ Ya t(strlit "result")br /\ frames=fs /\ mode=0)).
Proof.
intros M P O Top Rv Md Br Room Cap Chain E.
destruct(N.lt_ge_cases slot 15)as[Lt|Last].
- destruct(YkMb s t br root rv(w2n sp)hi slot fs free Lt Top Rv Br Room Cap Chain E)
as(T & S & Mode & G & Ch & Rank).
exists root,(BranchFrame(slot+1)::fs),2;split;[exact T|split;[exact Mode|split]].
+ unfold YaL;rewrite G;exact P.
+ split;[exact Ch|split;[exact Rank|left;auto 6]].
- assert(Lim:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
assert(slot=15)by lia;subst slot.
destruct(YiKn s t hp fp sp hi br root rv fs M P O Top Rv Md Br Room Cap Chain E)
as(parent & T & Res & Mode & Ptr & Ch).
exists parent,fs,0;split;[exact T|split;[exact Mode|split;[exact Ptr|split;[exact Ch|split]]]].
+ apply YfM2.
+ right;auto.
Qed.
End QbvE.

Module QaGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import QbvE QvO.
Definition YaKi := match snd YmS with If _ _(If _ _(If _ _ p))=>p|_=>panLang.Skip end.
Definition Ycej := match YaKi with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Lemma Yavr {F} (s:state 64 F)root :
Ya s Yhp(n2w 0) -> Ya s YbF root -> root<>n2w 0 ->
evaluate(snd YmS,s)=evaluate(YaKi,s).
Proof.
intros M T NZ;cbv[YmS snd Yh guestFn__decode_witness_node_body body YaKi].
etransitivity;[apply Yn1;rewrite(branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply Yn1;rewrite(branch_guard _ _ _ _ M);reflexivity|].
apply Yn1;rewrite(branch_guard _ _ _ _ T);destruct(bool_decide(root=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity].
Qed.

Lemma YaVS {F} (s t:state 64 F)rv(sp:word 64) :
Ya s(strlit "result")rv -> w2n rv+32<=w2n sp ->
evaluate(Ycej,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ Yuy s t(w2n sp).
Proof.
intros R Room E;cbv[Ycej YaKi YmS snd Yh guestFn__decode_witness_node_body body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]eqn:G end;try discriminate E.
destruct(negb _).
- cbn[eval extra.OPT_MMAP]in G;destruct(FLOOKUP(locals s) (strlit "hash"))as[[[h]| | ]|]eqn:H;try discriminate G.
destruct(YbE s t(increment(strlit "result") (n2w 24)) (Var Local(strlit "hash"))_ h(Ybc s _ rv(n2w 24)R)H E)as(_ & _ & Other).
destruct(Ybi _ _ _ _ E)as[L Gl];split;[exact Gl|split;[exact L|]].
intros a Above;apply Other;intros ->;rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|split;[reflexivity|unfold Yuy;intros;reflexivity]].
Qed.

Lemma YbDb {F} (s t:state 64 F)root p q :
Ya s YbF root -> memory s(root+n2w 8)%w=Word(n2w 2) ->
evaluate(If(Cmp Equal(panLang.Load One(increment YbF(n2w 8))) (panLang.Const(n2w 1)))p q,s)=(None,t) ->
evaluate(q,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
rewrite(Ybc s _ _(n2w 8)Top)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.

Theorem YcgY {F} (s t:state 64 F)hp fp sp hi br root rv slot fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd YmS,s)=(None,t) ->
exists top frames mode,Ya t YbF top /\ Ya t Yhp(n2w mode) /\
YaL t hp fp sp /\ witness_chain(memory t) (w2n sp)hi top frames /\
Ynk free frames mode<Ynk free(BranchFrame slot::fs)0 /\
((slot<15 /\ Ya t(strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs /\ mode=2) \/
(slot=15 /\ Ya t(strlit "result")br /\ frames=fs /\ mode=0)).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YbDb z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).
destruct(YdSB z u hp fp sp hi br root rv slot fs free
(YP _ _ _ _ Update M)Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R)
(Words Yhp(n2w 0)ltac:(discriminate)Md)ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)
as(newtop & frames & mode & T & Mode & P & C & Rank & Next).
exists newtop,frames,mode;split;[apply YcI;[discriminate|exact T]|split;[apply YcI;[discriminate|exact Mode]|]].
split;[exact P|split;[exact C|split;[exact Rank|]]].
destruct Next as[(Lt & Slot & Fs & Md2)|(Last & Result & Fs & Md0)].
- left;split;[exact Lt|split;[apply YcI;[discriminate|exact Slot]|auto]].
- right;split;[exact Last|split;[apply YcI;[discriminate|exact Result]|auto]].
Qed.
End QaGp.

Module Q48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Definition Yesq := [(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)].
Lemma YduB : FLOOKUP Yi(strlit "node_new_ext")=
Some(Yesq,(Yh guestFn_node_new_ext,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YduH {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)hp fp sp v :
lookup_code Yi(strlit "node_new_ext")args=Some(pc,(ls,rt)) ->
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> YZs s t hp 56 v.
Proof.
intros L C Ptr Ord E;unfold lookup_code in L;rewrite YduB in L.
destruct(_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
unfold Yesq in R.
inversion R as[|? a ? tail A R1];subst;clear R.
inversion R1 as[|? b ? rest B R2];subst;clear R1.
inversion R2 as[|? c ? last D R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct a as[a| | ],b as[b| | ],c as[c| | ];try discriminate A;try discriminate B;try discriminate D.
eapply YaNP in E;[exact E|exact C|exact(proj1 Ptr)|exact(proj1(proj2 Ord))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[]]]];
cbn[set_locals locals Yesq];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma YaBj {F} (s t:state 64 F)hp fp sp size v :
YaL s hp fp sp -> YbK hp fp sp -> YZs s t hp size v ->
YaL t(Yaa hp(n2w size))fp sp /\ YbK(Yaa hp(n2w size))fp sp.
Proof.
intros(_ & Fp & Sp) (L & H & FpL & Order & Cap & Ah & Af & As0) (_ & Room & Ceiling & G & _).
split.
- unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- change(w2n Yy)with scratchStart in Ceiling.
unfold YbK;repeat split;try assumption;try lia;apply aligned_align.
Qed.

Definition YaZi := match YaKi with Dec _ _ _(Seq _(If _ p _))=>p|_=>panLang.Skip end.

Theorem Yesv {F} (s t:state 64 F)hp fp sp root hi fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s Yhp(n2w 0) -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
evaluate(YaZi,s)=(None,t) ->
exists prev,Ya t YbF prev /\ Ya t(strlit "result")hp /\ Ya t Yhp(n2w 0) /\
YaL t(Yaa hp(n2w 56))fp sp /\ YbK(Yaa hp(n2w 56))fp sp /\
w2n hp+56<=w2n(Yaa hp(n2w 56)) /\ witness_chain(memory t) (w2n sp)hi prev fs /\
Ynk free fs 0<Ynk free(ExtensionFrame::fs)0.
Proof.
intros M Ptr O Top Mode Cap Chain E.
destruct(Ya3 _ _ _ _ E)as(u & Guard & Rest).
pose proof(YMq _ _ s u(proj1 M)Guard)as ->.
destruct(YdH _ _ _ _ _ _ Rest)as(ck & z & Read & B & ->).
set(start:=set_var(strlit "ck")ck s)in B.
destruct(Ya3 _ _ _ _ B)as(v & Guard2 & Build).
pose proof(YMq _ _ start v(proj1 M)Guard2)as ->.
destruct(Yhj _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "node_new_ext")args=Some(pc,(ls,rt)))in L;rewrite C in L.
pose proof(YduH _ _ _ _(dec_clock start)alloc hp fp sp value L C Ptr O Run)as Fresh.
destruct(YaBj _ _ _ _ _ _ _ Ptr O Fresh)as(NewPtr & NewOrder).
assert(Floor:w2n Yy<=w2n sp).
{ change(w2n Yy)with scratchStart;destruct O as(_ & _ & low & ok & _);lia. }
pose proof(Yf1G(dec_clock start)alloc hp 56 value(w2n sp)hi root _ Fresh Floor Cap Chain)as Live.
destruct Fresh as(-> & Room & Ceiling & Globals & Outside).
set(entry:=set_var(strlit "ex") (ValWord hp) (set_locals(locals start)alloc))in Tail.
assert(Ready:Ya entry(strlit "ex")hp /\ Ya entry YbF root /\ Ya entry Yhp(n2w 0)).
{ unfold Ya,entry,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Ex & T & Md).
change(evaluate(YbeL(strlit "ex"),entry)=(None,y))in Tail.
destruct(YfYo(strlit "ex")entry y root hp(w2n sp)hi ExtensionFrame fs free
ltac:(discriminate)Ex T Md ltac:(clear -Room Ceiling Floor;lia)Cap Live Tail)as(prev & EndT & Res & EndM & G & Ch & Rank).
exists prev;assert(PtrY:YaL y(Yaa hp(n2w 56))fp sp)by(unfold YaL;rewrite G;exact NewPtr).
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact EndT]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Res]]|].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact EndM]]|].
split;[exact PtrY|split;[exact NewOrder|split;[exact Room|split;assumption]]].
Qed.

Lemma YcmE {F} (s t:state 64 F)root p q :
Ya s YbF root -> memory s(root+n2w 8)%w=Word(n2w 1) ->
evaluate(If(Cmp Equal(panLang.Load One(increment YbF(n2w 8))) (panLang.Const(n2w 1)))p q,s)=(None,t) ->
evaluate(p,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
rewrite(Ybc s _ _(n2w 8)Top)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.
Theorem YbYP {F} (s t:state 64 F)hp fp sp hi root rv fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
evaluate(snd YmS,s)=(None,t) ->
exists prev,Ya t YbF prev /\ Ya t(strlit "result")hp /\ Ya t Yhp(n2w 0) /\
YaL t(Yaa hp(n2w 56))fp sp /\ YbK(Yaa hp(n2w 56))fp sp /\
w2n hp+56<=w2n(Yaa hp(n2w 56)) /\ witness_chain(memory t) (w2n sp)hi prev fs /\
Ynk free fs 0<Ynk free(ExtensionFrame::fs)0.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YcmE z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).
destruct(Yesv z u hp fp sp root hi fs free(YP _ _ _ _ Update M)
Pz O Tz(Words Yhp(n2w 0)ltac:(discriminate)Md)Cap Cz Run)
as(prev & T & Res & Mode & P & Ord & Room & C & Rank).
exists prev;split;[apply YcI;[discriminate|exact T]|].
split;[apply YcI;[discriminate|exact Res]|].
split;[apply YcI;[discriminate|exact Mode]|].
split;[exact P|split;[exact Ord|split;[exact Room|split;assumption]]].
Qed.
End Q48.

Module QpH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Definition YfA0 dst f args := Call(Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",
Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 3)]))))f args : prog 64.
Lemma Y8e {F} (s t:state 64 F)args r :
code s=Yi -> evaluate(Call(Some(None,None)) (strlit "mpt_fail")args,s)=(r,t) ->
normal_or_return r -> False.
Proof.
intros C E Good;destruct(YbI _ _ _ _ _ E Good)as(vs & pc & ls & rt & v & z & _ & L & Run & _).
unfold lookup_code in L;rewrite C,mpt_fail_lookup in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
eapply Yc3x;exact Run.
Qed.

Lemma YaMa {F} dst f args tail(s t:state 64 F)out :
code s=Yi ->
evaluate(Seq(YfA0 dst f args)tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code Yi f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
unfold YfA0 in E;rewrite(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
rewrite C in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate E.
- destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
match type of E with context[evaluate(Call _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(Call _ _ _,handler))as[[r|]u]eqn:H;[injection E as -> ->|].
all:exfalso;exact(Y8e handler _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)H I).
Qed.

Fixpoint ends_path(p:prog 64) :=
match p with
| panLang.Return _ | Raise _ _=>true
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q=>ends_path q
| If _ p q=>ends_path p && ends_path q
| _=>false end.
Lemma Y5r {F} p : ends_path p=true -> forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;intros Good st t E;try discriminate Good.
- destruct(YdH _ _ _ _ _ _ E)as(? & ? & _ & B & _);eapply IHp;eassumption.
- destruct(QaY.Ya3 _ _ _ _ E)as(? & _ & B);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Good as[L R];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct(Yhj _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ? & ? & _ & _ & _ & B & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_ && _)%bool;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Lemma Y12 {F} g p q(s t:state 64 F)out :
ends_path p=true ->
evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return out),t) ->
evaluate(p,s)=(Some(panSem.Return out),t) \/ evaluate(q,s)=(Some(panSem.Return out),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(p,s))as[[r|]u]eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact(Y5r p End s u P)].
Qed.
Lemma after_mpt_guard {F} g args tail(s t:state 64 F)out :
code s=Yi -> evaluate(Seq(If g(Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->
evaluate(tail,s)=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;exact E].
destruct(evaluate(Call _ _ _,s))as[[r|]u]eqn:H;[injection E as -> ->|];exfalso;exact(Y8e s _ _ _ C H I).
Qed.
End QpH.

Module QaDd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import QpH.
Import Parameters.
Lemma Y4j {F} a b c d(s t:state 64 F)value :
evaluate(panLang.Return(panLang.RStruct[a;b;c;d]),s)=(Some(panSem.Return value),t) ->
exists w x y z,eval s a=Some w /\ eval s b=Some x /\ eval s c=Some y /\ eval s d=Some z /\
value=panSem.RStruct[w;x;y;z] /\ t=empty_locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];
destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate.
cbn[option.OPTION_BIND];destruct(_<=?_);[intros[= <- <-];eauto 12|discriminate].
Qed.
Lemma YdyD {F} hash pc ls rt(s t:state 64 F)hp fp sp v :
lookup_code Yi(strlit "node_new_hashed") [ValWord hash]=Some(pc,(ls,rt)) ->
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> YZs s t hp 32 v.
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_hashed")=
Some([(strlit "hash",One)],(Yh guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
intros L C Ptr O E. unfold lookup_code in L. rewrite D in L. destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply Yi03 in E;[exact E|exact C|exact(proj1 Ptr)|exact(proj1(proj2 O))|].
intros key[<-|[]];cbn[set_locals locals];eexists;reflexivity.
Qed.

Definition YgUt(v:panSem.v 64) (hp:word 64) :=
(exists ptr,v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] /\ w2n ptr+32<=w2n hp) \/
(exists data size(hash:word 64),v=panSem.RStruct[ValWord(n2w 1);data;size;ValWord hash]).
Definition YkLg {F} (s t:state 64 F) (hp fp sp:word 64)v :=
exists hp',w2n hp<=w2n hp' /\ YbK hp' fp sp /\ YaL t hp' fp sp /\
Yuy s t(w2n sp) /\ YgUt v hp'.

Theorem Yb9a {F} (s t:state 64 F)hp fp sp out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
YkLg s t hp fp sp out.
Proof.
intros M Ptr O E;unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it & u & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(YaMa _ _ _ _ start y out(proj1 M)B)as(args & pc & ls & rt & v & z & _ & L & Run & Rest).
set(input:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YXO _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaRj _ _ _ _ input z v L(proj1 M)Run)as(tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in * end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y12 in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y4j _ _ _ _ _ _ _ Inline)as(w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
destruct Post as(_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
apply Y12 in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y4j _ _ _ _ _ _ _ Empty)as(w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as(_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|left;exists(n2w 0);split;[reflexivity|]]]]].
change(32<=w2n hp);destruct O as[Low _];change(2701131776<=w2n hp)in Low;lia. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof(Ya3v _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in * end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y12 in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y4j _ _ _ _ _ _ _ Hit)as(w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as <-.
destruct PostDB as(_ & _ & P & _ & High);exists hp;split;[lia|split;[exact O|split;[exact P|split;[exact High|right;eauto 6]]]]. }
destruct(Ya8 _ _ _ _ _ _ _ _ Miss)as(argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as(Map & _ & P & _ & High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YdyD hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
destruct(YaBj _ _ _ _ _ _ _ P O Fresh)as[NewP NewO].
destruct Fresh as(-> & Room & Limit & _ & Outside).
destruct(Y4j _ _ _ _ _ _ _ Ret)as(w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
exists(Yaa hp(n2w 32));split;[clear -Room;lia|split;[exact NewO|split;[exact NewP|split]]].
- intros addr Above;change(memory alloc addr=memory s addr);rewrite Outside.
+ exact(High addr Above).
+ right;destruct O as(_ & _ & Low & Order & _);change(w2n Yy)with scratchStart in Limit;clear -Room Limit Above Low Order;lia.
- left;exists hp;auto.
Qed.
End QaDd.

Module QA2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import QRB Qd3 Qdz QaKt Qiz QfX.
Import SourceSemantics.
Definition Yan0 := match Yh guestFn_key_to_nibbles with Dec _ _ _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition YeLf := While(chunk_guard(strlit "i") (strlit "n")4 true)Yan0.
Fixpoint byte_assign_block(p:prog 64) :=
match p with Dec _ _ _ q=>byte_assign_block q | Seq a b=>byte_assign_block a && byte_assign_block b
| StoreByte _ _ | Assign Local _ _=>true | _=>false end.
Lemma YY6 {F} p : byte_assign_block p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> Yaw8 r.
Proof.
induction p;intros Good st u r E;try discriminate Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as <- <-;exact I).
destruct(evaluate(p,_))as[o t]eqn:P;injection E as <- <-;exact(IHp Good _ _ _ P).
- destruct v;[|discriminate Good];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;exact I.
- destruct(eval st e)as[[[w]| | ]|],(eval st e0)as[[[v]| | ]|];try(injection E as <- <-;exact I).
destruct(mem_store_byte _ _ _ _ _);injection E as <- <-;exact I.
- destruct(evaluate(p1,st))as[[z|]t]eqn:L;apply Bool.andb_true_iff in Good as[A B].
+ injection E as <- <-;exact(IHp1 A _ _ _ L).
+ exact(IHp2 B _ _ _ E).
Qed.

Lemma YlMc {F} (s t:state 64 F)i n :
Ya s(strlit "i")i -> Ya s(strlit "n")n ->
evaluate(YeLf,s)=(None,t) ->
w2n n<w2n i+4*(clock s-clock t)+4.
Proof.
remember(clock s)as fuel;revert s i Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> I N E;unfold YeLf in E;rewrite evaluate_eqn in E;cbn[evaluate_body chunk_guard eval]in E.
rewrite N,(Ybc s _ i(n2w 4)I)in E;cbn[ValWord word_cmp]in E.
change(word_hs n(i+n2w 4)%w)with(negb(word_lo n(i+n2w 4)%w))in E;rewrite word_lo_w2n in E.
assert(Bound:w2n(i+n2w 4)%w<=w2n i+4).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 4:word 64))with 4;apply N.Div0.mod_le. }
destruct(N.ltb_spec(w2n n) (w2n(i+n2w 4)%w))as[Stop|Go].
- injection E as <-;lia.
- destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yan0,dec_clock s))as[[z|]u]eqn:B.
{ pose proof(YY6 Yan0 eq_refl _ _ _ B)as K;destruct z;contradiction || discriminate E. }
pose proof(YhS(strlit "i")Yan0 4 eq_refl(dec_clock s)i I)as Inc;rewrite B in Inc.
pose proof(YhS(strlit "n")Yan0 0 eq_refl(dec_clock s)n N)as Keep;rewrite B,(proj1 WORD_ADD_0)in Keep.
pose proof(evaluate_clock _ _ _ _ B)as T;cbn[clock dec_clock set_clock]in T.
specialize(IH(clock u)ltac:(lia)u _ eq_refl Inc Keep E).
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.

Lemma Ybb5 {F} g p(s t:state 64 F)value :
byte_assign_block p=true -> evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- destruct r;try discriminate E;pose proof(YY6 p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma YjMw {F} : @Ysi F YeLf(Yj2 4).
Proof.
change(Yj2 4)with((1+0)*Yj2(4*1)).
apply(Yez9 _ _(strlit "key") (strlit "i")1 4 true 0);try reflexivity;try solve[split;reflexivity || discriminate].
intros st r t M E _;pose proof(QhQ.YCX Yan0 0 eq_refl st)as B;rewrite E in B;exact B.
Qed.
Theorem Yh7K {F} (s t:state 64 F)n value :
mapped s -> Ya s(strlit "n")n ->
evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return value),t) ->
w2n n<4*Yj2 4+4.
Proof.
intros M N E;destruct(returned_decl _ _ _ _ _ _ _ E)as(i & done0 & [= <-] & B & _).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
destruct(Ydl _ _ _ _ _(fun s0 t0 v=>Ybb5 _ Yan0 s0 t0 v eq_refl)B)as(u & Loop & _).
pose proof(YjMw entry None u M Loop ltac:(discriminate))as Price.
assert(I:Ya entry(strlit "i") (n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N':Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(YlMc entry u(n2w 0)n I N' Loop)as Work;change(w2n(n2w 0:word 64))with 0 in Work;lia.
Qed.

Lemma YjMu {F} key n dst pc ls sh(s t:state 64 F)v :
mapped s -> lookup_code Yi(strlit "key_to_nibbles") [key;ValWord n;dst]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> w2n n<4*Yj2 4+4.
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
intros M L E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply Yh7K;[| |exact E];[exact M|].
unfold Ya;cbn[set_locals locals];change(FLOOKUP(FEMPTY |+ (strlit "key",key) |+ (strlit "n",ValWord n) |+ (strlit "out",dst)) (strlit "n")=Some(ValWord n));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Corollary YeiX {F} key(n:word 64)dst pc ls sh(s t:state 64 F)v :
mapped s -> lookup_code Yi(strlit "key_to_nibbles") [key;ValWord(n-n2w 1)%w;dst]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
0<w2n n /\ 2*w2n n+8<dimword 64 /\ w2n(n2w 2*n)%w=2*w2n n.
Proof.
intros M L E;pose proof(YjMu _ _ _ _ _ _ s t v M L E)as K.
change(4*Yj2 4+4)with 31104957936 in K.
destruct(N.eq_dec(w2n n)0)as[Z|NZ].
- assert(n=n2w 0)by(apply word_eq_w2n;exact Z);subst n;vm_compute in K;discriminate.
- rewrite word_sub_w2n in K by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n(n2w 1:word 64))with 1 in K;change(dimword 64)with 18446744073709551616.
split;[lia|split;[lia|unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(2*w2n n<18446744073709551616);lia]].
Qed.
End QA2.

Module Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import QRB Qd3 Qdz QaKt Qiz QfX.
Import SourceSemantics.
Import alignment.
Import QA2 QbN.
Definition YdA {F} (s t:state 64 F) (start len:N) :=
forall a,w2n a+8<=start \/ start+len<=w2n a -> memory t a=memory s a.

Lemma YDQ {F} dst src(s t:state 64 F)addr start len :
eval s dst=Some(ValWord addr) -> start<=w2n addr<start+len ->
evaluate(StoreByte dst src,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\ YdA s t start len.
Proof.
intros A In E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s src)as[[[w]| | ]|];try discriminate E.
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory s(byte_align addr));destruct(classical_dec _);[injection E as <-|discriminate E].
split;[reflexivity|split;[reflexivity|]];intros a Range;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|];[subst a|reflexivity];unfold byte_align in Range;rewrite w2n_align in Range.
change(w2n addr/8*8+8<=start \/ start+len<=w2n addr/8*8)in Range;lia.
Qed.

Definition scaled_index : exp 64 := Panop Mul[panLang.Const(n2w 2);Var Local(strlit "i")].
Definition Yb4f(offset:N) : exp 64 :=
Op Add([Var Local(strlit "out");scaled_index] ++ if offset=?0 then[]else[panLang.Const(n2w offset)]).
Lemma Ycs4 {F} (s:state 64 F)dst x offset :
Ya s(strlit "out")dst -> Ya s(strlit "i") (n2w x) ->
eval s(Yb4f offset)=Some(ValWord(dst+n2w(2*x+offset))%w).
Proof.
intros D X;unfold Yb4f;destruct(N.eqb_spec offset 0)as[->|NZ];cbn[scaled_index eval extra.OPT_MMAP app];
rewrite D,X.
- change(Some(ValWord(dst+(n2w 2*n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(2*x+0))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w,N.add_0_r;reflexivity.
- change(Some(ValWord(dst+(n2w 2*n2w x+(n2w offset+n2w 0)))%w)=Some(ValWord(dst+n2w(2*x+offset))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Inductive nibble_chunk(d:N) : prog 64 -> Prop :=
| nibble_increment : nibble_chunk d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
| nibble_decl key sh e p : key<>strlit "out" -> key<>strlit "i" -> nibble_chunk d p -> nibble_chunk d(Dec key sh e p)
| nibble_byte k e p : k<2*d -> nibble_chunk d p ->
nibble_chunk d(Seq(StoreByte(Yb4f k)e)p).
Definition Ybhv := match Yh guestFn_key_to_nibbles with Dec _ _ _(Seq _(Seq(While _ p)_))=>p|_=>panLang.Skip end.
Ltac nibble_shape :=
first[apply nibble_increment |apply nibble_decl;[discriminate|discriminate|nibble_shape]
| lazymatch goal with |- nibble_chunk _(Seq(StoreByte(Op _[_;_;panLang.Const(n2w ?k)])_)_)=>apply(nibble_byte _ k);[lia|nibble_shape]
| |- nibble_chunk _(Seq(StoreByte(Op _[_;_])_)_)=>apply(nibble_byte _ 0);[lia|nibble_shape]end].
Lemma YcYO : nibble_chunk 4 Yan0 /\ nibble_chunk 1 Ybhv.
Proof. split;cbv[Yan0 Ybhv Yh guestFn_key_to_nibbles body];nibble_shape. Qed.

Lemma Yh1Z {F} d p : nibble_chunk d p -> forall(s t:state 64 F)dst x size,
Ya s(strlit "out")dst -> Ya s(strlit "i") (n2w x) ->
x+d<=size -> w2n dst+2*size<=dimword 64 -> evaluate(p,s)=(None,t) ->
globals t=globals s /\ YdA s t(w2n dst) (2*size).
Proof.
induction 1;intros s t dst x size D X Fit Cap E.
- destruct(YcU _ _ _ _ E)as(? & _ & ->);split;[reflexivity|intros a Range;reflexivity].
- destruct(YdH _ _ _ _ _ _ E)as(v & z & _ & B & ->).
apply(IHnibble_chunk(set_var key v s)z dst x size);[| |exact Fit|exact Cap|exact B];
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(Ya3 _ _ _ _ E)as(u & W & Tail).
pose proof(Ycs4 s dst x k D X)as A.
assert(Bound:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size)by(rewrite Yq by lia;lia).
destruct(YDQ _ _ s u _ _ _ A Bound W)as(Loc & G & Outside).
assert(Du:Ya u(strlit "out")dst)by(unfold Ya;rewrite Loc;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite Loc;exact X).
destruct(IHnibble_chunk _ _ _ _ _ Du Xu Fit Cap Tail)as(Gt & Ot).
split;[congruence|intros a R;rewrite Ot,Outside by exact R;reflexivity].
Qed.

Lemma YeLg {F} full d p size dst :
nibble_chunk d p -> byte_assign_block p=true -> nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 -> nested_stride(strlit "n")p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+2*size<=dimword 64 ->
forall x(s t:state 64 F),x<=size -> cursor s(strlit "i") (strlit "n")x size -> Ya s(strlit "out")dst ->
evaluate(While(chunk_guard(strlit "i") (strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size /\ cursor t(strlit "i") (strlit "n")y size /\ Ya t(strlit "out")dst /\
globals t=globals s /\ YdA s t(w2n dst) (2*size).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YXf _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as <-;exists x;split;[exact Bound|split;[exact Cur|split;[exact D|split;[reflexivity|intros a R;reflexivity]]]]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(YY6 p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as[I Narg];destruct(Yh1Z d p Shape(dec_clock s)u dst x size D I Go Cap B)as(G & Mem).
pose proof(YhS _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhS _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhS _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(y & End & C & Dt & Gt & Mt).
exists y;split;[exact End|split;[exact C|split;[exact Dt|split;[exact(eq_trans Gt G)|]]]].
intros a H;rewrite Mt by exact H;exact(Mem a H).
Qed.

Theorem YbuY {F} (s t:state 64 F)dst n v :
Ya s(strlit "out")dst -> Ya s(strlit "n")n ->
w2n n+4<dimword 64 -> w2n dst+2*w2n n<=dimword 64 ->
evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ YdA s t(w2n dst) (2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & final & [= <-] & Run & ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _ Yan0 a b w eq_refl)Run)as(u & Wide & Tail).
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _ Ybhv a b w eq_refl)Tail)as(z & Narrow & Ret).
assert(DS:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i") (strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(YeLg true 4 Yan0(w2n n)dst(proj1 YcYO)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS Wide)as(x & Small & C & Du & G & M).
destruct(YeLg false 1 Ybhv(w2n n)dst(proj2 YcYO)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z Small C Du Narrow)as(_ & _ & _ & _ & G' & M').
pose proof(YoG _ _ _ Ret)as ->.
split;[exact(eq_trans G' G)|intros a A;change(memory z a=memory s a);rewrite M' by exact A;exact(M a A)].
Qed.
End Qbc.

Module Qgk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Lemma Yxb {F} (s:state 64 F)op args value : eval s(Op op args)=Some value ->
exists w,value=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[destruct(list.EVERY _ _)|];try discriminate.
destruct(wordLang.word_op _ _);[intros[= <-];eauto|discriminate].
Qed.
Lemma YlFg {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)v :
lookup_code Yi(strlit "rlp_item_total_unchecked")args=Some(pc,(ls,rt)) ->
evaluate(pc,s)=(Some(panSem.Return v),t) -> exists w,v=ValWord w.
Proof.
intros L E;unfold lookup_code in L;rewrite Yd3l in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert(Done:checks s(Yh guestFn_rlp_item_total_unchecked) (fun _=>False) (fun val=>exists w,val=ValWord w)).
{ unfold Yh;cbn[guestFn_rlp_item_total_unchecked body].
Ltac scalar_path :=
cbv beta;lazymatch goal with
| |- checks _(Dec _ _ _ _)_ _ => apply YauU;intros ? ?;scalar_path
| |- checks _(DecCall _ _ _ _ _)_ _=>apply YdmN;intros ? ? ?;scalar_path
| |- checks _(Seq _ _)_ _=>apply Yaqu;scalar_path
| |- checks _(If _ _ _)_ _=>apply YaMW;[intros ? ? ?|intro];scalar_path
| |- checks _ panLang.Skip _ _=>apply YaMY;scalar_path
| |- checks _(panLang.Return _)_ _=>apply YaMX;intros val V;first[eapply Yxb;exact V|injection V as <-;eauto]
end.
scalar_path. }
exact(Done _ _ E).
Qed.

Lemma YfOR {F} (s t:state 64 F)arr i :
code s=Yi -> Ya s(strlit "arr")arr -> Ya s(strlit "i")i ->
evaluate(Yaph,s)=(None,t) ->
globals t=globals s /\ Ya t(strlit "i") (i+n2w 1)%w /\
forall a,a<>Yom arr i -> a<>(Yom arr i+n2w 8)%w -> memory t a=memory s a.
Proof.
intros C Arr Id E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Run & Write & ->).
change(extra.OPT_MMAP(eval s) [Op Add[Var Local(strlit "p");Var Local(strlit "off")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Op Add[Var Local(strlit "p");Var Local(strlit "off")]))as[addr|]eqn:Sum;[|discriminate Args].
destruct(YDM _ _ _ _ Sum)as(p & off & P & O & _).
rewrite C in Look;set(entry:=set_locals ls(dec_clock s))in Run.
pose proof(Yhlq _ _ _ _ Look entry z _ C Run)as MG.
destruct(YlFg _ _ _ _ entry z val Look Run)as[len ->].
set(dest:=set_var(strlit "total") (ValWord len) (set_locals(locals s)z))in *.
assert(Local:forall k w,k<>strlit "total" -> Ya s k w -> Ya dest k w).
{ unfold dest,Ya;cbn[set_var set_locals locals];intros;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Len:Ya dest(strlit "total")len)by(unfold dest,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ye8M dest u arr i p off len(Local(strlit "arr")arr ltac:(discriminate)Arr)
(Local(strlit "i")i ltac:(discriminate)Id) (Local(strlit "p")p ltac:(discriminate)P)
(Local(strlit "off")off ltac:(discriminate)O)Len Write)as(_ & _ & Idx & G & Outside).
unfold Yx in MG;injection MG as Mem Glob.
split;[exact(eq_trans G Glob)|split;[apply YcI;[discriminate|exact Idx]|]].
intros a D1 D2;change(memory u a=memory s a);rewrite(Outside _ D1 D2);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem YirS {F} (s t:state 64 F)arr count idx :
code s=Yi -> Ya s(strlit "arr")arr ->
Ya s(strlit "count") (n2w count) -> Ya s(strlit "i") (n2w idx) ->
idx<=count -> count<dimword 64 -> w2n arr+count*16<=dimword 64 ->
evaluate(YaEg,s)=(None,t) -> globals t=globals s /\
forall a,YwE arr(count*16)a -> memory t a=memory s a.
Proof.
remember(count-idx)as fuel eqn:F0;revert s idx F0.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s idx -> C Arr Count I Less Bnd Cap E;unfold YaEg in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Count,I in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec idx count)as[More|Done].
2:{ injection E as <-;split;[reflexivity|intros;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yaph,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Yaod Yaph eq_refl _ _ _ Step)as Ord.
destruct r;try contradiction;discriminate E. }
destruct(YfOR(dec_clock s)u arr(n2w idx)C Arr I Step)as(G & Next & Outside).
rewrite word_add_n2w in Next.
assert(Stable:forall k,framed k Yaph=true -> FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k Ok;exact(Ybl k _ Ok _ _ _ Step Logic.I)).
assert(Arr':Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact Arr).
assert(Count':Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact Count).
destruct(IH(count-(idx+1))ltac:(lia)u(idx+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)
Arr' Count' Next ltac:(lia)Bnd Cap E)as(Gt & Final).
split;[exact(eq_trans Gt G)|intros a Bounds;rewrite Final by exact Bounds;apply Outside].
- intro Eq;subst a;unfold YwE in Bounds;rewrite(proj1(Yzr arr idx 8))in Bounds.
assert(A:w2n(arr+n2w(idx*16))%w=w2n arr+idx*16)by(apply QZ.Yq;lia).
rewrite A in Bounds;lia.
- intro Eq;subst a;unfold YwE in Bounds;rewrite(proj2(Yzr arr idx 8))in Bounds.
assert(A:w2n(arr+n2w(idx*16+8))%w=w2n arr+(idx*16+8))by(apply QZ.Yq;lia).
rewrite A in Bounds;lia.
Qed.
End Qgk.

Module QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import Qgk Qae Q48.
Import Parameters.
Lemma YAB {F} size pc ls rt(s t:state 64 F)hp fp sp val :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
lookup_code Yi(strlit "alloc") [ValWord size]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->
val=ValWord hp /\ w2n hp+w2n size<=w2n(Yaa hp size) /\
YaL t(Yaa hp size)fp sp /\ YbK(Yaa hp size)fp sp /\ memory t=memory s.
Proof.
intros C P O L E;unfold lookup_code in L;rewrite Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(YdK _ _ size _)in E;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord size)) (strlit "n")=Some(ValWord size));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(base & At & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base))in At;rewrite(proj1 P)in At;injection At as <-.
specialize(Room(proj1(proj2 O))).
assert(Fresh:YZs s t hp(w2n size) (ValWord hp)).
{ unfold YZs;rewrite n2w_w2n;repeat first[reflexivity|assumption|split];intros;rewrite Mem;reflexivity. }
destruct(YaBj s t hp fp sp(w2n size)_ P O Fresh)as[Pt Ot];rewrite n2w_w2n in Pt,Ot;auto 7.
Qed.

Definition Yc9V {F} (s t:state 64 F)hp fp sp count :=
let limit:=Yaa hp(n2w(count*16))in
w2n hp+count*16<=w2n limit /\ YaL t limit fp sp /\ YbK limit fp sp /\
YabU s t(w2n hp) /\ Yuy s t(w2n sp).
Theorem Yg7Z {F} (s t:state 64 F)hp fp sp out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\
(w2n count*16<dimword 64 -> Yc9V s t hp fp sp(w2n count)).
Proof.
intros M Ptr O E;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Endian & _).
unfold Yh in E;cbn[guestFn_rlp_list_to_slices body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & counted & u & Arg & L & Run & Allocate & ->).
rewrite(proj1 M)in L;set(input:=set_locals ls(dec_clock s))in Run.
assert(Pre:QsL.framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
destruct(YeFR _ _ _ _ L s input counted hp fp sp val Pre Run)as(Map & _ & P & Below & High).
set(start:=set_var(strlit "count")val(set_locals(locals s)counted))in Allocate.
destruct(Ya8 _ _ _ _ _ _ _ _ Allocate)as(vs & b & l & sh & arr & allocated & y & Size & Lookup & Build & Init & ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Size;rewrite FLOOKUP_UPDATE in Size.
destruct val as[[count] | | ];try discriminate Size.
change(Some[ValWord(count*n2w 16)%w]=Some vs)in Size;injection Size as <-.
assert(C:code start=Yi)by exact(proj1 Map);rewrite C in Lookup.
destruct(YAB _ _ _ _(dec_clock start)allocated hp fp sp arr C P O Lookup Build)
as(-> & Room & Ptr' & Ord & Mem).
set(array:=set_var(strlit "arr") (ValWord hp) (set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i & z & [= <-] & Init2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off & v & [= <-] & Finish & ->).
match type of Finish with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq YaEg(panLang.Return(panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")])),entry)=(Some(panSem.Return out),v))in Finish.
destruct(Ydl _ _ _ _ _(Yd42 _ Yaph eq_refl)Finish)as(done0 & Loop & Ret).
assert(Id:Ya entry(strlit "i") (n2w 0) /\ Ya entry(strlit "arr")hp /\ Ya entry(strlit "count")count).
{ unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Id as(I & A & N).
assert(A':Ya done0(strlit "arr")hp)by(unfold Ya;rewrite(Ybl(strlit "arr")YaEg eq_refl _ _ _ Loop Logic.I);exact A).
assert(N':Ya done0(strlit "count")count)by(unfold Ya;rewrite(Ybl(strlit "count")YaEg eq_refl _ _ _ Loop Logic.I);exact N).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP]in Ret;rewrite A',N' in Ret;cbn[option.OPTION_BIND]in Ret.
destruct(_<=?_);[injection Ret as <- <-|discriminate Ret].
exists count;split;[reflexivity|intros Fits].
replace(count*n2w 16)%w with(n2w(w2n count*16):word 64)in * by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
assert(Count:Ya entry(strlit "count") (n2w(w2n count)))by(rewrite n2w_w2n;exact N).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Build)C).
destruct(YirS entry done0 hp(w2n count)0 Ce A Count I ltac:(lia) (w2n_lt count)
ltac:(pose proof(w2n_lt(Yaa hp(n2w(w2n count*16))));clear -Room H;lia)Loop)as(G & Other).
split;[exact Room|split;[change(YaL done0(Yaa hp(n2w(w2n count*16)))fp sp);unfold YaL;rewrite G;exact Ptr'|split;[exact Ord|split]]].
- split;[exact Dom|split;[exact Endian|]];intros addr Low;change(memory done0 addr=memory s addr);rewrite Other by(left;exact Low).
change(memory allocated addr=memory s addr);rewrite Mem;apply(proj2(proj2 Below));destruct O as(_ & H & Fp & _);lia.
- intros addr Above;change(memory done0 addr=memory s addr);rewrite Other;[change(memory allocated addr=memory s addr);rewrite Mem;exact(High addr Above)|].
right;destruct Ord as(_ & Limit & Fp & Le & _);clear -Room Limit Fp Le Above;lia.
Qed.
End QhD.

Module Qbta.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qae Qat QaF QaJ.
Definition YGg {F} p(s:state 64 F) (P:state 64 F->Prop) :=
let '(r,t):=evaluate(p,s)in match r with None=>P t | Some Error|Some TimeOut=>True|_=>False end.
Lemma Ycic {F} p q(s:state 64 F)P :
YGg p s(fun u=>YGg q u P) -> YGg(Seq p q)s P.
Proof.
unfold YGg;rewrite(evaluate_eqn(Seq p q));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[r|]u];[destruct r|];auto.
Qed.
Lemma Ybo9 {F} i n d body size(P:state 64 F->Prop)
(stable:forall s,P s -> P(dec_clock s)) (positive:0<d) (small:size+d<dimword 64)
(step:forall x s,x+d<=size -> cursor s i n x size -> P s ->
YGg body s(fun u=>cursor u i n(x+d)size /\ P u)):
forall x s,x<=size -> cursor s i n x size -> P s ->
YGg(chunk i n d body)s(fun u=>cursor u i n(YzR x size d)size /\ P u).
Proof.
intros x;remember(size-x)as rem eqn:measure;revert x measure;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x -> s le cur pre;unfold YGg at 1;unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(YXf _ _ _ _ true _ _ cur le small ltac:(discriminate)).
destruct(N.leb_spec(x+d)size)as[more|done].
- change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s=?0);[exact Logic.I|].
pose proof(step x(dec_clock s)more cur(stable _ pre))as B;unfold YGg in B.
destruct(evaluate(body,dec_clock s))as[[res|]u];[destruct res;exact Logic.I || contradiction|].
destruct B as[C T];pose proof(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u more C T)as next.
assert(same:YzR(x+d)size d=YzR x size d).
{ unfold YzR,chunk_count;replace(size-x)with((size-(x+d))+1*d)by lia;rewrite N.div_add by lia;nia. }
unfold YGg,chunk in next;rewrite same in next;exact next.
- change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb];unfold YzR,chunk_count;rewrite N.div_small by lia;rewrite N.mul_0_r,N.add_0_r;exact(conj cur pre).
Qed.

Definition YaeX {F} (origin:state 64 F)base size(u:state 64 F) :=
Ya u(strlit "dst")base /\ globals u=globals origin /\
forall a,YwE base size a -> memory u a=memory origin a.
Lemma YhCY {F} e(s:state 64 F)P addr :
eval s e=Some(ValWord addr) ->
(forall(u:state 64 F),locals u=locals s -> globals u=globals s ->
(forall a,a<>addr -> memory u a=memory s a) -> P u) ->
YGg(Store e(Const(n2w 0)))s P.
Proof.
intros A finish;unfold YGg;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite A.
cbn[ValWord flatten mem_stores];unfold mem_store;destruct(classical_dec(pred_set.IN addr(memaddrs s)));[|exact Logic.I].
apply finish;try reflexivity;intros a diff;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma region_store {F} (origin s:state 64 F)base size x addr e :
cursor s(strlit "i") (strlit "n")x size -> YaeX origin base size s ->
eval s e=Some(ValWord addr) -> w2n base<=w2n addr<w2n base+size ->
YGg(Store e(Const(n2w 0)))s(fun u=>cursor u(strlit "i") (strlit "n")x size /\ YaeX origin base size u).
Proof.
intros C[D[G mem]]A valid;apply(YhCY _ _ _ _ A);intros u L glob keep.
split;[unfold cursor,Ya;rewrite L;exact C|split;[unfold Ya;rewrite L;exact D|split;[congruence|]]].
intros a O;rewrite keep;[exact(mem _ O)|intros ->;unfold YwE in O;lia].
Qed.
Definition Ye31 {F} (s:state 64 F) (base:word 64) (x size:N) (e:exp 64) :=
exists addr,eval s e=Some(ValWord addr) /\ w2n base<=w2n addr<w2n base+size.
Lemma Yh1S {F} (s:state 64 F)base x size :
Ya s(strlit "dst")base -> Ya s(strlit "i") (n2w x) -> x<size ->
w2n base+size<=dimword 64 ->
Ye31 s base x size(Op Add[Var Local(strlit "dst");Var Local(strlit "i")]).
Proof.
intros D I X R;exists(base+n2w x)%w;split.
- cbn[eval extra.OPT_MMAP];rewrite D,I;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small x)by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma Yh1T {F} (s:state 64 F)base x off size :
Ya s(strlit "dst")base -> Ya s(strlit "i") (n2w x) -> x+off<size ->
w2n base+size<=dimword 64 ->
Ye31 s base x size(Op Add[Var Local(strlit "dst");Var Local(strlit "i");Const(n2w off)]).
Proof.
intros D I X R;exists(base+n2w(x+off))%w;split.
- cbn[eval extra.OPT_MMAP];rewrite D,I;change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
- unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(x+off))by lia;rewrite N.mod_small by lia;lia.
Qed.

Lemma YbV5 {F} p(s:state 64 F) (P Q:state 64 F->Prop) :
YGg p s P -> (forall u,P u -> Q u) -> YGg p s Q.
Proof. unfold YGg;destruct(evaluate(p,s))as[[r|]u];[destruct r|];auto. Qed.
Lemma Yh2B {F} (s origin:state 64 F)base size x e p(P:state 64 F->Prop) :
cursor s(strlit "i") (strlit "n")x size -> YaeX origin base size s ->
Ye31 s base x size e ->
(forall u,cursor u(strlit "i") (strlit "n")x size -> YaeX origin base size u -> YGg p u P) ->
YGg(Seq(Store e(Const(n2w 0)))p)s P.
Proof.
intros cur region(addr & A & B)tail;apply Ycic;eapply YbV5;
[exact(region_store origin s base size x addr e cur region A B)|intros u[C R];apply tail;assumption].
Qed.
Lemma Yh2A {F} origin base size x d(s:state 64 F) :
cursor s(strlit "i") (strlit "n")x size -> YaeX origin base size s ->
YGg(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))s
(fun u=>cursor u(strlit "i") (strlit "n") (x+d)size /\ YaeX origin base size u).
Proof.
intros[I Len] [Dst[G Mem]];unfold YGg;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybc _ _ _ _ I),word_add_n2w.
destruct(is_valid_value _ _ _ _);[|exact Logic.I].
unfold cursor,YaeX,Ya;cbn[set_kvar set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
Definition zero_parts := match Y1U guestFn_memzero with Some p=>p|None=>Build_scan_parts(Const(n2w 0))panLang.Skip panLang.Skip panLang.Skip panLang.Skip(Const(n2w 0))end.
Ltac zero_stores size base d cur reg more room :=
lazymatch goal with
| |- YGg(Seq(Store _ _)_)_ _ =>
eapply Yh2B;[exact cur|exact reg|
first[eapply Yh1T|eapply Yh1S];[exact(proj1 reg)|exact(proj1 cur)|lia|exact room]
|let st:=fresh "st" in let C:=fresh "C" in let R:=fresh "R" in intros st C R;zero_stores size base d C R more room]
| _=>apply Yh2A;assumption
end.
Lemma Yfk5 {F} origin base size(s:state 64 F)x :
cursor s(strlit "i") (strlit "n")x size -> YaeX origin base size s ->
x+32<=size -> w2n base+size<=dimword 64 ->
YGg(wide_block zero_parts)s(fun u=>cursor u(strlit "i") (strlit "n") (x+32)size /\ YaeX origin base size u).
Proof. intros C R more room;cbv[wide_block zero_parts Y1U guestFn_memzero body];zero_stores size base 32 C R more room. Qed.
Lemma Yfk6 {F} origin base size(s:state 64 F)x :
cursor s(strlit "i") (strlit "n")x size -> YaeX origin base size s ->
x+8<=size -> w2n base+size<=dimword 64 ->
YGg(word_block zero_parts)s(fun u=>cursor u(strlit "i") (strlit "n") (x+8)size /\ YaeX origin base size u).
Proof. intros C R more room;cbv[word_block zero_parts Y1U guestFn_memzero body];zero_stores size base 8 C R more room. Qed.
End Qbta.

Module Qdr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qae Qat Qbta QaX Qfx.
Lemma YcG8 {F} p tail(s t:state 64 F)value P :
YGg p s P -> evaluate(Seq p tail,s)=(Some(panSem.Return value),t) ->
exists u,P u /\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
unfold YGg;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[res|]u];[destruct res|];intuition discriminate || eauto.
Qed.
Lemma YbQf {F} g p(s:state 64 F) : eval s g=Some(ValWord(n2w 0)) -> evaluate(While g p,s)=(None,s).
Proof. intros G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. Qed.
Definition YbjD {F} origin base size x(s:state 64 F) :=
cursor s(strlit "i") (strlit "n")x size /\ YaeX origin base size s.
Lemma YlUh {F} origin base(s:state 64 F) :
YbjD origin base 176 0 s -> w2n base+176<=dimword 64 ->
YGg(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts))
(chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YbjD origin base 176 176).
Proof.
intros[C R]room;apply Ycic;eapply YbV5.
- exact(Ybo9 _ _ 32(wide_block zero_parts)176(YaeX origin base 176) (fun st H=>H)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(fun x st more cur region=>Yfk5 origin base 176 st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n")160 176)in Cur.
change(YGg(chunk(strlit "i") (strlit "n")8(word_block zero_parts))u
(fun t=>cursor t(strlit "i") (strlit "n") (YzR 160 176 8)176 /\ YaeX origin base 176 t)).
exact(Ybo9 _ _ 8(word_block zero_parts)176(YaeX origin base 176) (fun st H=>H)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(fun x st more cur region=>Yfk6 origin base 176 st x cur region more room)160 u ltac:(lia)Cur Region).
Qed.
Lemma Yd9Q {F} (s:state 64 F)base : Ya s(strlit "dst")base -> aligned 3 base ->
eval s(alignment_test zero_parts)=Some(ValWord(n2w 1)).
Proof.
intros D A;apply aligned_bitwise_and in A;change(base && n2w 7)%w with(base && n2w 7)%w in A.
cbn[zero_parts alignment_test Y1U guestFn_memzero body eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(if bool_decide((base && n2w 7)%w=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1))).
rewrite(proj2(bool_decide_spec _)A);reflexivity.
Qed.

Lemma Yh4p {F} (s t:state 64 F)base value :
Ya s(strlit "dst")base -> Ya s(strlit "n") (n2w 176) ->
aligned 3 base -> w2n base+176<=dimword 64 ->
evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return value),t) ->
value=ValWord(n2w 0) /\ globals t=globals s /\ forall a,YwE base 176 a -> memory t a=memory s a.
Proof.
intros D N A room E;change(Yh guestFn_memzero)with(Y2b(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & [= <-] & B & ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YbjD s base 176 0 entry)by
(unfold YbjD,cursor,YaeX,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity).
pose proof(YlUh s base entry start room)as passes.
destruct(YcG8(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YbjD s base 176 176)ltac:(unfold YGg;rewrite Yrz;[exact passes|apply Yd9Q with(base:=base);[exact(proj1(proj2 start))|exact A]])B)
as(mid & [cur[dst[glob same]]] & tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;
match type of tail with context[evaluate(?lp,mid)] =>
let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by
(apply YbQf;first[exact(YXf mid _ _ 8 true 176 176 cur ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(discriminate))
|exact(YXf mid _ _ 1 false 176 176 cur ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(reflexivity))]);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y1U guestFn_memzero body evaluate_body eval]in tail;
destruct(_<=?_)in tail;[injection tail as <- <-;repeat split;assumption|discriminate].
Qed.

Lemma Yp5 {F} fn args p(s t:state 64 F)out :
evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->
exists vs pc ls sh value u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)fn vs=Some(pc,(ls,sh)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) /\
evaluate(p,set_locals(locals s)u)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;rewrite(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate;destruct(evaluate(pc,_))as[[r|]u]eqn:U;[destruct r|];try discriminate.
destruct(negb _);[discriminate|];intro T;exists vs,pc,ls,sh,v,u;repeat split;assumption || reflexivity.
Qed.
Lemma YX1 : FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma Ydnl {F} (s z:state 64 F)base pc ls sh value :
code s=Yi -> lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->
aligned 3 base -> w2n base+176<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
globals z=globals s /\ forall a,YwE base 176 a -> memory z a=memory s a.
Proof.
intros C L A room E;unfold lookup_code in L;rewrite C,YX1 in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
apply(Yh4p _ _ base _)in E;[exact(proj2 E)| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yaqk {F} (s t:state 64 F)base value :
code s=Yi -> FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yy -> aligned 3 base ->
evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->
YZs s t base 176 value.
Proof.
intros C H safe aligned_base E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn[extra.OPT_MMAP eval]in args;injection args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ init)as Cu.
apply(YdK _ _(n2w 176)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p & start & reserve & ceiling & -> & mem & glob);change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p))in start;rewrite H in start;injection start as <-.
pose proof(reserve safe)as size_bound;change(w2n(n2w 176:word 64))with 176 in size_bound.
assert(room:w2n base+176<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(nd:=set_var _ _ _)in fields;destruct(Yp5 _ _ _ _ _ _ fields)as(vs & pc & ls & sh & ret & z & args & L & clear & tail).
cbn[extra.OPT_MMAP eval]in args;unfold nd in args;cbn[set_var set_locals locals]in args;rewrite FLOOKUP_UPDATE in args;injection args as <-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
destruct(Ydnl nd z base pc ls sh ret Cn L aligned_base room clear)as(unchanged & clean).
set(after:=set_locals(locals nd)z)in tail.
set(last:=match Yan4 guestFn_node_new_branch with Seq _ p=>p|_=>panLang.Skip end).
change(evaluate(last,after)=(Some(panSem.Return value),v))in tail.
assert(W:Ya after(strlit "nd")base)by
(unfold Ya,after,nd;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YeAh(strlit "nd") []176 last eq_refl after v base value W ltac:(intros k[])room tail)as(-> & G & region).
unfold YZs;repeat split;try assumption.
- change(globals v=globals s |+ (strlit "heap_ptr",ValWord(Yaa base(n2w 176))));rewrite G;change(globals z=globals s |+ (strlit "heap_ptr",ValWord(Yaa base(n2w 176))));rewrite unchanged;exact glob.
- intros a O;change(memory v a=memory s a);rewrite(region _ O);change(memory z a=memory s a);rewrite(clean _ O);change(memory u a=memory s a);rewrite mem;reflexivity.
Qed.
End Qdr.

Module QaLC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import QRB Qd3 Qdz QaKt Qiz QfX.
Import SourceSemantics.
Import alignment.
Import QA2 QbN.
Import Qbc QhD Qdr Qgk.
Import Parameters.
Definition Yci2 g src := If g(Seq(StoreByte(Var Local(strlit "out"))src)
(Assign Local(strlit "k") (panLang.Const(n2w 1))))panLang.Skip : prog 64.
Lemma compact_first_byte {F} g src(s t:state 64 F)dst :
Ya s(strlit "out")dst -> Ya s(strlit "k") (n2w 0) -> evaluate(Yci2 g src,s)=(None,t) ->
exists k:N,k<=1 /\ Ya t(strlit "k") (n2w k) /\
(forall name,name<>strlit "k" -> FLOOKUP(locals t)name=FLOOKUP(locals s)name) /\
globals t=globals s /\ YdA s t(w2n dst)1.
Proof.
intros D K E;unfold Yci2 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(Ya3 _ _ _ _ E)as(u & W & SetK).
destruct(YDQ(Var Local(strlit "out"))src s u dst(w2n dst)1 D ltac:(lia)W)as(L & G & Mem).
destruct(YcU _ _ _ _ SetK)as(one & [= <-] & ->).
exists 1;split;[lia|split;[unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|split]].
+ intros key Ne;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence.
+ split;assumption.
- rewrite evaluate_eqn in E;injection E as <-;exists 0;split;[lia|split;[exact K|split;[auto|split;[reflexivity|intros a H;reflexivity]]]].
Qed.

Lemma YeiZ {F} g src(s t:state 64 F)w :
evaluate(Yci2 g src,s)<>(Some(panSem.Return w),t).
Proof.
intro H;unfold Yci2 in H;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[v]| | ]|];try discriminate H;destruct(negb _).
- exact(YY6(Seq(StoreByte(Var Local(strlit "out"))src)
(Assign Local(strlit "k") (panLang.Const(n2w 1))))eq_refl s t _ H).
- rewrite evaluate_eqn in H;discriminate H.
Qed.
Lemma YerX {F} key n dst pc ls rt(s t:state 64 F)v :
lookup_code Yi(strlit "key_to_nibbles") [ValWord key;ValWord n;ValWord dst]=Some(pc,(ls,rt)) ->
w2n n+4<dimword 64 -> w2n dst+2*w2n n<=dimword 64 ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ YdA s t(w2n dst) (2*w2n n).
Proof.
assert(D:FLOOKUP Yi(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
intros L Fit Cap E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply YbuY in E;[exact E| | |exact Fit|exact Cap];
unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Definition Ycmw {F} (s t:state 64 F)hp fp sp(n:word 64)v :=
let hp':=Yaa hp(n2w 2*n)%w in
exists(len leaf:word 64),v=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] /\
w2n len<=2*w2n n /\ w2n hp+2*w2n n<=w2n hp' /\
YaL t hp' fp sp /\ YbK hp' fp sp /\ Yuy s t(w2n sp).

Theorem Yh61 {F} (s t:state 64 F)hp fp sp p n val :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Yh guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
Ycmw s t hp fp sp n val.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn_compact_to_nibbles body]in E.
apply after_mpt_guard in E;[|exact(proj1 M)].
Ltac decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(name & u & V & B & ->);clear E;rename B into E.
decl E byte0 Byte;decl E first_nibble First;decl E leaf Leaf.
destruct(Yxb _ _ _ _ Leaf)as(flag & ->).
decl E odd Odd;match type of E with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Words:Ya start(strlit "p")p /\ Ya start(strlit "n")n /\ Ya start(strlit "is_leaf")flag).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as(Ps & Ns & Fl).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & b & ls & rt & base & allocated & z & Size & L & Run & Init & ->).
cbn[extra.OPT_MMAP eval]in Size;rewrite Ns in Size;injection Size as <-.
assert(C:code start=Yi)by exact(proj1 M);rewrite C in L.
destruct(YAB(n2w 2*n)%w b ls rt(dec_clock start)allocated hp fp sp base C Ptr O L Run)as(-> & Room & Pt & Ot & Mem).
decl Init k0 K0;injection K0 as <-.
match type of Init with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:Ya entry(strlit "out")hp /\ Ya entry(strlit "k") (n2w 0) /\
Ya entry(strlit "p")p /\ Ya entry(strlit "n")n /\ Ya entry(strlit "is_leaf")flag).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Keys as(D & K & Pe & Ne & Fe).
destruct(Ydl _ _ _ _ _(YeiZ _ _)Init)as(u & Write & Tail).
destruct(compact_first_byte _ _ entry u hp D K Write)as(k & Max & Ku & Loc & G & High).
assert(Kept:forall key w,key<>strlit "k" -> Ya entry key w -> Ya u key w)
by(intros key w Dif V;unfold Ya;rewrite Loc by exact Dif;exact V).
pose proof(Kept(strlit "p")p ltac:(discriminate)Pe)as Pu.
pose proof(Kept(strlit "n")n ltac:(discriminate)Ne)as Nu.
pose proof(Kept(strlit "out")hp ltac:(discriminate)D)as Du.
pose proof(Kept(strlit "is_leaf")flag ltac:(discriminate)Fe)as Fu.
destruct(Yp5 _ _ _ u _ _ Tail)as(vs & pc & ls2 & sh & result0 & done0 & Args & Look & Convert & Ret).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as <-.
repeat rewrite(proj1 WORD_ADD_0)in Look.
assert(Mu:mapped u)by(eapply YP;[exact Write|exact(YP _ _ _ _ Run M)]).
rewrite(proj1 Mu)in Look.
pose proof(YeiX(ValWord(p+n2w 1)%w)n(ValWord(hp+n2w k)%w)pc ls2 sh(dec_clock u)done0 result0 Mu Look Convert)as(NZ & Fits & Width).
rewrite Width in Room.
assert(Sub:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);reflexivity).
assert(Plus:w2n(hp+n2w k)%w=w2n hp+k)by(apply Yq;pose proof(w2n_lt(Yaa hp(n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct(YerX _ _ _ _ _ _(dec_clock u)done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof(w2n_lt(Yaa hp(n2w 2*n)%w));clear -NZ Room H Max;lia)Convert)as(Gt & Mt).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP set_locals locals]in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn[option.OPTION_BIND]in Ret;repeat rewrite(proj1 WORD_ADD_0)in Ret.
match type of Ret with context[if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
unfold Ycmw;exists(n2w k+n2w 2*(n-n2w 1))%w,flag;split;[rewrite(proj1 WORD_ADD_0);reflexivity|split].
- unfold word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616 in *.
change(2 mod 18446744073709551616)with 2;rewrite Sub,!N.mod_small by lia;lia.
- split;[exact Room|split;[|split;[exact Ot|]]].
+ change(YaL done0(Yaa hp(n2w 2*n)%w)fp sp);unfold YaL;rewrite Gt;change(YaL u(Yaa hp(n2w 2*n)%w)fp sp);unfold YaL;rewrite G;exact Pt.
+ intros a Above;change(memory done0 a=memory s a).
assert(Ceil:w2n(Yaa hp(n2w 2*n)%w)<=w2n sp)by(destruct Ot as(_ & A & B & Lw & _);lia).
rewrite Mt by(right;rewrite Plus,Sub;clear -Room NZ Max Above Ceil;lia).
change(memory u a=memory s a);rewrite High by(right;clear -Room NZ Above Ceil;lia).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.

Corollary compact_call_range {F} p n pc ls sh(s t:state 64 F)hp fp sp val :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
lookup_code Yi(strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> Ycmw s t hp fp sp n val.
Proof.
assert(D:FLOOKUP Yi(strlit "compact_to_nibbles")=
Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_compact_to_nibbles,Comb[One;One;One])))
by(vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply Yh61 in E;[exact E|exact M|exact P|exact O| |];
match goal with |- Ya _ ?key ?word => change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord word))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaLC.

Module QaEQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import Qgk Qae Q48.
Import Parameters.
Import QhD QpH.
Definition list_site := match Yh guestFn__decode_step with
| Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition alternatives := match list_site with
| DecCall _ _ _ _(Dec _ _ _(Seq(If _ small _) (Seq _ large)))=>(small,large)
| _=>(panLang.Skip,panLang.Skip)end.
Definition Yb2J key n : exp 64 := Cmp key(RField 1(Var Local(strlit "sl"))) (panLang.Const(n2w n)).
Lemma YfMy {F} (s t:state 64 F)arr count out :
code s=Yi -> FLOOKUP(locals s) (strlit "sl")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->
evaluate(Seq(If(Yb2J Equal 2) (fst alternatives)panLang.Skip)
(Seq(If(Yb2J NotEqual 17) (panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)])panLang.Skip) (snd alternatives)),s)=(Some(panSem.Return out),t) ->
(count=n2w 2 /\ evaluate(fst alternatives,s)=(Some(panSem.Return out),t)) \/
(count=n2w 17 /\ evaluate(snd alternatives,s)=(Some(panSem.Return out),t)).
Proof.
intros C Sl E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E.
assert(G:eval s(Yb2J Equal 2)=Some(ValWord(if bool_decide(count=n2w 2)then n2w 1 else n2w 0)))by(cbn[Yb2J eval];rewrite Sl;reflexivity).
rewrite G in E.
destruct(bool_decide(count=n2w 2))eqn:T.
- apply bool_decide_spec in T;left;split;[exact T|].
destruct(evaluate(fst alternatives,s))as[[r|]u]eqn:B;[injection E as -> ->;reflexivity|exfalso;exact(Y5r(fst alternatives)eq_refl _ _ B)].
- rewrite(evaluate_eqn panLang.Skip)in E;change(evaluate(Seq(If(Yb2J NotEqual 17) (panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)])panLang.Skip) (snd alternatives),s)=(Some(panSem.Return out),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E.
assert(G2:eval s(Yb2J NotEqual 17)=Some(ValWord(if negb(bool_decide(count=n2w 17))then n2w 1 else n2w 0)))by(cbn[Yb2J eval];rewrite Sl;reflexivity).
rewrite G2 in E.
destruct(bool_decide(count=n2w 17))eqn:V.
+ apply bool_decide_spec in V;rewrite(evaluate_eqn panLang.Skip)in E;right;auto.
+ destruct(evaluate(panLang.Call(Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w 4)],s))as[[r|]u]eqn:B;[injection E as -> ->|];exfalso;exact(Y8e s _ _ _ C B I).
Qed.

Theorem YdqP {F} (s t:state 64 F)hp fp sp out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists(count:word 64) (entry final:state 64 F),Yc9V s entry hp fp sp(w2n count) /\ mapped entry /\
Ya entry(strlit "arr")hp /\
(forall k,k<>strlit "sl" -> k<>strlit "arr" -> FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\
globals t=globals final /\ memory t=memory final /\
((count=n2w 2 /\ evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\ evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros M Ptr O E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & b & ls & rt & sl & z & u & _ & L & Call & Body & ->).
assert(D:FLOOKUP Yi(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?st)=_=>set(input:=st)in * end.
destruct(Yg7Z input z hp fp sp sl M Ptr O Call)as(count & -> & Frame).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(array & final & Read & Dispatch & ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as <-.
match type of Dispatch with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sl:FLOOKUP(locals entry) (strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count])).
{ unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Me:mapped entry)by exact(YP _ _ _ _ Call M).
pose proof(YfMy entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(Small:w2n count*16<dimword 64)by(destruct Choice as[[-> _]|[-> _]];vm_compute;reflexivity).
exists count,entry,final;split;[exact(Frame Small)|split;[exact Me|split]].
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|split;[reflexivity|split;[reflexivity|exact Choice]]].
intros key D1 D2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaEQ.

Module QaMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition Yci1 := match fst alternatives with
| DecCall _ _ _ _(Seq _(DecCall _ _ _ _ cont)) => cont
| _ => panLang.Skip end.

Theorem YemH {F} (s t:state 64 F)hp fp sp arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ YaL entry hp' fp sp /\ YbK hp' fp sp /\ w2n hp<=w2n hp' /\
Yuy s entry(w2n sp) /\ Ya entry(strlit "arr")arr /\
Ya entry(strlit "p")p /\ Ya entry(strlit "n")n /\
FLOOKUP(locals entry) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(Yci1,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
pose proof(YaRj _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag & key & size & total & ->).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXO _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>destruct(compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as(len & flag & -> & Fit & Room & Pt & Ot & High2)end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(Yaa hp(n2w 2*size)%w),hp,len,flag.
split;[exact(YP _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change(memory done0 a=memory s a);rewrite High2 by exact Bound;apply High,Bound.
- repeat split;try reflexivity;try exact Finish;
unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End QaMb.

Module QaEo.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qaw QhP Q51 QaBQ Qa7 Qat.
Definition Ycs2 {F} (t:state 64 F)value(hp fp sp:word 64)fs top f :=
exists q,value=Yvq q /\ q<>n2w 0 /\ w2n fp<=w2n q /\ w2n q+88<=w2n sp /\
YaL t hp fp q /\ YbK hp fp q /\ YLn(memory t)q f /\
witness_chain(memory t) (w2n sp)scratchEnd top fs.
Definition scratch_site key := DecCall key One(strlit "scratch_alloc") [Const(n2w 88)] (Y3p key).
Lemma Yg2U {F} key f(s t:state 64 F)value hp fp sp top fs :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs ->
(forall(z u:state 64 F)q v,let entry:=set_var key(ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p key,entry)=(Some(panSem.Return v),u) -> Yb8m entry u q v f) ->
evaluate(scratch_site key,s)=(Some(panSem.Return value),t) -> Ycs2 t value hp fp sp fs top f.
Proof.
intros C[Hp[Fp Sp]] (low & cap & floor & order & upper & Ah & Af & As0)chain ready E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & sh & ptr & z & u & Args & L & call & body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite C in L.
unfold lookup_code in L;rewrite YyY in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
apply(Yya(n2w 88)_ _ _)in call;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 88:word 64))) (strlit "n")=Some(ValWord(n2w 88)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct call as(p & l & S & Fp' & above & room & -> & mem & glob).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord l))in Fp';rewrite Sp in S;rewrite Fp in Fp';injection S as <-;injection Fp' as <-.
set(q:=Ypx(n2w 88)sp)in *.
specialize(room order);change(w2n(n2w 88:word 64))with 88 in room;pose proof(w2n_lt sp)as bounded.
destruct(ready z u q value ltac:(lia)body)as(-> & Gu & FF & outside).
exists q;split;[reflexivity|split;[intros eq;rewrite eq in above;change(w2n fp<=0)in above;unfold scratchStart in floor;lia|]].
split;[exact above|split;[exact room|split]].
- unfold YaL;cbn[YcP set_locals globals];rewrite Gu;cbn[set_var set_locals globals];rewrite glob;cbn[set_locals dec_clock set_clock globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- split;[|split;[exact FF|]].
+ unfold YbK;repeat split;try assumption;try lia;unfold q,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
+ apply(YIZ fs(memory s) (memory u) (w2n sp));[lia|vm_compute;discriminate| |exact chain].
intros a range;rewrite outside by(right;lia);change(memory z a=memory s a);rewrite mem;reflexivity.
Qed.

Theorem YhOP {F} (s t:state 64 F)hp fp sp top fs br arr p n value :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs ->
Ya s(strlit "br")br -> Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return value),t) -> Ycs2 t value hp fp sp fs top(BranchFrame 0).
Proof.
intros C P O chain B A source len;apply(Yg2U _ _ _ _ _ _ _ _ _ _ C P O chain).
intros z u q v entry;apply(Yb1h entry u q br arr p n v);
unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
Theorem YiHs {F} (s t:state 64 F)hp fp sp top fs arr p n np nl flag value :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
witness_chain(memory s) (w2n sp)scratchEnd top fs ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(scratch_site(strlit "rec"),s)=(Some(panSem.Return value),t) -> Ycs2 t value hp fp sp fs top ExtensionFrame.
Proof.
intros C P O chain A source len CN;apply(Yg2U _ _ _ _ _ _ _ _ _ _ C P O chain).
intros z u q v entry;apply(Yb1l entry u q arr p n np nl flag v);
unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End QaEo.

Module Qbho.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Definition YaO3 := match Yci1 with Seq(If _ leaf _)_ => leaf | _ => panLang.Skip end.
Definition Ybrs := match Yci1 with Seq _ ext => ext | _ => panLang.Skip end.
Lemma Yb5R {F} (s t:state 64 F)out :
evaluate(Yci1,s)=(Some(panSem.Return out),t) ->
evaluate(YaO3,s)=(Some(panSem.Return out),t) \/ evaluate(Ybrs,s)=(Some(panSem.Return out),t).
Proof.
intro E;change(evaluate(Seq(If(Cmp NotEqual(RField 2(Var Local(strlit "cn"))) (panLang.Const(n2w 0)))YaO3 panLang.Skip)Ybrs,s)=(Some(panSem.Return out),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| | ]|];try discriminate E;destruct(negb _).
- destruct(evaluate(YaO3,s))as[[r|]u]eqn:L;[injection E as -> ->;left;reflexivity|exfalso;exact(Y5r YaO3 eq_refl _ _ L)].
- rewrite(evaluate_eqn panLang.Skip)in E;right;exact E.
Qed.
Lemma YfZX {F} a b c d pc ls sh(s t:state 64 F)hp fp sp out :
lookup_code Yi(strlit "node_new_leaf") [ValWord a;ValWord b;ValWord c;ValWord d]=Some(pc,(ls,sh)) ->
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) -> YZs s t hp 64 out.
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
intros L M Ptr O E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply Yado in E;[exact E|exact(proj1 M)|exact(proj1 Ptr)|exact(proj1(proj2 O))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];
cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Theorem YbFj {F} (s t:state 64 F)hp fp sp path len flag p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(YaO3,s)=(Some(panSem.Return out),t) ->
out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\ w2n hp+64<=w2n(Yaa hp(n2w 64)) /\
YaL t(Yaa hp(n2w 64))fp sp /\ YbK(Yaa hp(n2w 64))fp sp /\
Yuy s t(w2n sp).
Proof.
intros M Ptr O Cn P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & vi0 & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YaRj _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag & vp & vn & total & ->).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXO _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & block & ls2 & rt2 & val & allocated & final & Values & Look & Call & Finish & ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YfZX _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call)as Fresh end.
destruct(YaBj _ _ _ _ _ _ _ Pz Oz Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & Ceil & G & Other).
match type of Finish with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:Ya entry(strlit "lf")hp /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Lf & Pe & Ne).
destruct(YcM _ _ _ _ _ _ Finish)as(a & W1 & Next).
destruct(YcM _ _ _ _ _ _ Next)as(b & W2 & Ret).
destruct(Ybi _ _ _ _ W1)as(L1 & G1).
destruct(Ybi _ _ _ _ W2)as(L2 & G2).
assert(La:Ya a(strlit "lf")hp)by(unfold Ya;rewrite L1;exact Lf).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite L1;exact Ne).
destruct(YbE _ _ _(Var Local(strlit "p"))_ _(Ybc entry _ _(n2w 8)Lf)Pe W1)as(_ & _ & First).
destruct(YbE _ _ _(Var Local(strlit "n"))_ _(Ybc a _ _(n2w 16)La)Na W2)as(_ & _ & Second).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP]in Ret;rewrite L2,L1,Lf in Ret.
cbn[option.OPTION_BIND]in Ret;match type of Ret with context[if ?cond then _ else _] => destruct cond end;[injection Ret as <- <-|discriminate Ret].
split;[reflexivity|split;[exact Room|split;[|split;[exact Ot|]]]].
- change(YaL b(Yaa hp(n2w 64))fp sp);unfold YaL;rewrite G2,G1;exact Pt.
- intros addr Bound;change(memory b addr=memory s addr).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_ & _ & FpL & Order & _);lia).
rewrite Second,First;try(intro Eq;subst addr;rewrite Yq in Bound by(pose proof(w2n_lt(Yaa hp(n2w 64)));clear -Room H;lia);clear -Floor Room Ceil Bound;lia).
change(memory allocated addr=memory s addr);rewrite Other by(right;clear -Floor Room Ceil Bound;lia);exact(High addr Bound).
Qed.
End Qbho.

Module QaFN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import QaDd Qa2F QpH QaJ QaF QaY QbN.
Import lemmas.
Definition YbjR := match snd YmS with If _ _(If _ p _)=>p|_=>panLang.Skip end.
Lemma YbYs {F} (s:state 64 F) : Ya s Yhp(n2w 2) ->
evaluate(snd YmS,s)=evaluate(YbjR,s).
Proof.
intro M;cbv[YbjR YmS snd Yh guestFn__decode_witness_node_body body].
etransitivity;[apply Yn1;rewrite(branch_guard _ _ _ _ M);reflexivity|].
apply Yrz;rewrite(branch_guard _ _ _ _ M);reflexivity.
Qed.

Lemma YfOA {F} (s t:state 64 F)root data size hash lo hi f fs :
Ya s YbF root ->
FLOOKUP(locals s) (strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);data;size;ValWord hash]) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(YbjT,s)=(None,t) ->
Ya t YbF root /\ Ya t Yhp(n2w 1) /\ globals t=globals s /\
witness_chain(memory t)lo hi root(f::fs) /\
FLOOKUP(locals t) (strlit "cur_p")=Some data /\ FLOOKUP(locals t) (strlit "cur_n")=Some size.
Proof.
intros Top R Cap Chain E;unfold YbjT in E;
cbv[YmS snd Yh guestFn__decode_witness_node_body body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite R in E.
destruct(Ya3 _ _ _ _ E)as(u & Save & Assigns).
pose proof(Ybc s YbF root(n2w 80)Top)as Addr;unfold increment,YbF in Addr.
assert(V:eval s(RField 3(Var Local(strlit "r")))=Some(ValWord hash))by(cbn[eval];rewrite R;reflexivity).
destruct(YbE _ _ _ _ _ _ Addr V Save)as(_ & _ & Same).
destruct(Ybi _ _ _ _ Save)as[L G].
destruct(Ya3 _ _ _ _ Assigns)as(v & SetP & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & SetN & SetMode).
destruct(YcU _ _ _ _ SetP)as(p & P & ->).
cbn[eval]in P;rewrite L,R in P;injection P as <-.
destruct(YcU _ _ _ _ SetN)as(n & Narg & ->).
cbn[eval set_var set_locals locals]in Narg;rewrite FLOOKUP_UPDATE,L,R in Narg;injection Narg as <-.
destruct(YcU _ _ _ _ SetMode)as(m & [= <-] & ->).
unfold Ya,YbF,Yhp in *;cbn[set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L.
repeat first[assumption|reflexivity|match goal with |- _ /\ _ => split end].
eapply Yd5Q;[| | |exact Cap|exact Chain|exact Same];lia.
Qed.

Lemma YhEv {F} p(s t:state 64 F) :
(fix local_assignments(p:prog 64) := match p with Assign Local _ _=>true | Seq a b=>local_assignments a && local_assignments b | _=>false end)p=true ->
evaluate(p,s)=(None,t) -> memory t=memory s.
Proof.
revert s t;induction p;intros a b Good E;try discriminate Good.
- destruct v;[|discriminate Good];destruct(YcU _ _ _ _ E)as(? & _ & ->);reflexivity.
- apply Bool.andb_true_iff in Good as[L R];destruct(Ya3 _ _ _ _ E)as(z & A & B).
rewrite(IHp2 _ _ R B);exact(IHp1 _ _ L A).
Qed.
Lemma Yc52 {F} (s t:state 64 F)root v hp :
Ya s YbF root -> FLOOKUP(locals s) (strlit "r")=Some v -> YgUt v hp ->
evaluate(YbjT,s)=(None,t) -> forall a,a<>(root+n2w 80)%w -> memory t a=memory s a.
Proof.
intros Top R Output E;unfold YbjT in E;cbv[YmS snd Yh guestFn__decode_witness_node_body body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite R in E.
destruct Output as[(child & -> & _)|(data & size & hash & ->)].
all:destruct(Ya3 _ _ _ _ E)as(u & Save & Assigns);apply YhEv in Assigns;[rewrite Assigns|reflexivity].
- exact(proj2(proj2(YbE s u(increment YbF(n2w 80)) (panLang.Const(n2w 0))_ _(Ybc _ _ _ _ Top)eq_refl Save))).
- assert(Val:eval s(RField 3(Var Local(strlit "r")))=Some(ValWord hash))by(cbn[eval];rewrite R;reflexivity).
exact(proj2(proj2(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Save))).
Qed.
Definition Yb6m {F} (s:state 64 F) (mode:N) (hp:word 64) :=
(mode=0 /\ exists child,Ya s(strlit "result")child /\ w2n child+32<=w2n hp) \/ mode=1.

Theorem YdSo {F} (s t:state 64 F)hp fp sp hi root f fs free :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s Yhp(n2w 2) -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(f::fs) ->
evaluate(snd YmS,s)=(None,t) ->
exists hp' mode,w2n hp<=w2n hp' /\ YaL t hp' fp sp /\ YbK hp' fp sp /\
Ya t YbF root /\ Ya t Yhp(n2w mode) /\ witness_chain(memory t) (w2n sp)hi root(f::fs) /\
(forall a,w2n sp<=w2n a -> a<>(root+n2w 80)%w -> memory t a=memory s a) /\
Yb6m t mode hp' /\ Ynk free(f::fs)mode<Ynk free(f::fs)2.
Proof.
intros M Ptr O T Mode Cap Chain E;rewrite(YbYs s Mode)in E.
destruct(YdH _ _ _ _ _ _ E)as(arr & u & Read & Body & ->).
set(start:=set_var(strlit "arr")arr s)in Body.
destruct(Yhj _ _ _ _ _ _ _ Body)as(args & pc & ls & rt & v & done0 & z & _ & L & Run & Tail & ->).
assert(D:FLOOKUP Yi(strlit "_resolve_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "_resolve_step")args=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set(input:=entry)in * end.
destruct(Yb9a input done0 hp fp sp v M Ptr O Run)as(hp' & Mono & O' & P & High & Output).
set(after:=set_var(strlit "r")v(set_locals(locals start)done0))in Tail.
change(evaluate(YbjT,after)=(None,z))in Tail.
assert(Top:Ya after YbF root).
{ unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert(Saved:FLOOKUP(locals after) (strlit "r")=Some v).
{ unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Live:witness_chain(memory after) (w2n sp)hi root(f::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];exact(High a Above). }
assert(Outside:forall a,w2n sp<=w2n a -> a<>(root+n2w 80)%w -> memory z a=memory s a).
{ intros a Above Other;rewrite(Yc52 after z root v hp' Top Saved Output Tail a Other);exact(High a Above). }
assert(End:forall mode,Ya z YbF root -> Ya z Yhp(n2w mode) ->
globals z=globals after -> witness_chain(memory z) (w2n sp)hi root(f::fs) -> Yb6m z mode hp' ->
Ynk free(f::fs)mode<Ynk free(f::fs)2 ->
exists hp2 m,w2n hp<=w2n hp2 /\ YaL(YcP s(YcP start z(strlit "r")) (strlit "arr"))hp2 fp sp /\ YbK hp2 fp sp /\
Ya(YcP s(YcP start z(strlit "r")) (strlit "arr"))YbF root /\
Ya(YcP s(YcP start z(strlit "r")) (strlit "arr"))Yhp(n2w m) /\
witness_chain(memory z) (w2n sp)hi root(f::fs) /\ (forall a,w2n sp<=w2n a -> a<>(root+n2w 80)%w -> memory z a=memory s a) /\ Yb6m(YcP s(YcP start z(strlit "r")) (strlit "arr"))m hp2 /\ Ynk free(f::fs)m<Ynk free(f::fs)2).
{ intros mode A B G Ch Next Rank;exists hp',mode;split;[exact Mono|split].
- change(YaL z hp' fp sp);unfold YaL;rewrite G;exact P.
- split;[exact O'|split;[apply YcI;[discriminate|apply YcI;[discriminate|exact A]]|]].
split;[apply YcI;[discriminate|apply YcI;[discriminate|exact B]]|split;[exact Ch|split;[exact Outside|split;[|exact Rank]]]].
destruct Next as[[Eq[child[Result Bound]]]|Eq];subst mode;[left;split;[reflexivity|exists child;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Result]]|exact Bound]]|right;reflexivity]. }
destruct Output as[(child & V & Room)|(data & size & hash & V)];rewrite V in Saved.
- destruct(YbOm false after z root child(n2w 0) (n2w 0) (w2n sp)hi f fs free Top Saved Cap Live Tail)as(A & B & Res & G & Ch & Rank).
apply(End 0 A B G Ch);[left;split;[reflexivity|exists child;auto]|exact Rank].
- destruct(YfOA after z root data size hash(w2n sp)hi f fs Top Saved Cap Live Tail)as(A & B & G & Ch & _).
apply(End 1 A B G Ch);[right;reflexivity|unfold Ynk;lia].
Qed.
End QaFN.
