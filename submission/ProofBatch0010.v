From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0008 ProofBatch0001 ProofBatch0003 ProofBatch0007 ProofBatch0004 ProofBatch0006 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common wordLang.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics Require ast.

Module QaI5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT Qdx.
Import QaJ6 Qbhp QaDe.
Lemma YeHO {F} (s:state 64 F)key a b c d :
YhX s key[a;b;c;d] ->
eval s(Yaf7 key)=Some(ValWord(YOY(N.even(limbs_value[a;b;c;d])))).
Proof.
intro H;unfold YhX in H;cbn[Yaf7 YO3 eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=
Some(ValWord(YOY(N.even(limbs_value[a;b;c;d]))))).
change(limbs_value[a;b;c;d])with(w2n a+18446744073709551616*limbs_value[b;c;d]).
rewrite N.even_add,N.even_mul.
change(N.even 18446744073709551616)with true. rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition other_locals {F} key aux(s t:state 64 F) := forall name,name<>key -> name<>aux ->
FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Local Opaque evaluate Yi.
Lemma Yf49 {F} (s t:state 64 F)key aux r a b c d :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" ->
code s=Yi -> YhX s key[a;b;c;d] -> YKF s aux -> YKF s(strlit "m") ->
evaluate(YaBv key aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ YhX t key(half_limbs[a;b;c;d]) /\ YKF t aux /\ other_locals key aux s t.
Proof.
intros D K M C H A Mod E nt;unfold YaBv in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;
rewrite(YcBp _ _ _ _ _ _ H)in E.
set(value:=packed(half_limbs[a;b;c;d])).
assert(V:is_valid_value s Local key value=true).
{ unfold is_valid_value;cbn[lookup_kvar];unfold YhX in H;rewrite H;apply bool_decide_spec;reflexivity. }
change(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d])))with value in E.
rewrite V in E;set(entry:=set_var key value s).
assert(keep:forall name,name<>key -> FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name diff;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(keep_quad:forall name,name<>key -> YKF s name -> YKF entry name).
{ intros name diff(i & j & k & l & W);exists i,j,k,l;unfold YhX;rewrite keep by exact diff;exact W. }
destruct(Yg4U entry aux r t C(keep_quad aux ltac:(congruence)A) (keep_quad(strlit "m")ltac:(congruence)Mod)E nt)
as[-> [At Rest]];split;[reflexivity|];split.
- unfold YhX;rewrite Rest by exact D;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _);congruence || reflexivity.
- split;[exact At|];intros name NK NA;rewrite Rest by exact NA;apply keep,NK.
Qed.

Inductive halves_to : N->N->Prop :=
| stop_odd x : N.even x=false -> halves_to x x
| strip_even x y : N.even x=true -> halves_to(N.div2 x)y -> halves_to x y.
Lemma Yf5m x y : halves_to x y ->
0<x /\ N.odd y=true /\ YarE y<=YarE x.
Proof.
intro T;induction T as[x O|x y E next(P & O & R)].
- split;[destruct x;[discriminate|lia]|];split;[rewrite <-N.negb_even,O;reflexivity|lia].
- assert(0<x)as X by(destruct x;[inversion P|lia]).
pose proof(Ykb5 x X E);repeat split;assumption || lia.
Qed.
Theorem Yf5c {F} key aux(s t:state 64 F)a b c d :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" -> code s=Yi ->
YhX s key[a;b;c;d] -> YKF s aux -> YKF s(strlit "m") ->
evaluate(YacX key aux,s)=(None,t) ->
exists i j k l,YhX t key[i;j;k;l] /\ halves_to(limbs_value[a;b;c;d]) (limbs_value[i;j;k;l]) /\
YKF t aux /\ other_locals key aux s t.
Proof.
intros D K M;remember(clock s)as n eqn:Eq;revert s t a b c d Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d Eq Code H A Mod E.
unfold YacX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite(YeHO _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d]))eqn:G;cbn[YOY ValWord bool_decide negb]in E.
2:{ injection E as <-;exists a,b,c,d;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E.
destruct(evaluate(YaBv key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(Yf49(dec_clock s)u _ _ _ _ _ _ _ D K M Code H A Mod B nt)as[-> [W[Au Keep]]].
assert(Mu:YKF u(strlit "m")).
{ destruct Mod as(i & j & k & l & Mt);exists i,j,k,l;unfold YhX;rewrite Keep by congruence;exact Mt. }
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YQy a b) (YQy b c) (YQy c d) (word_lsr d 1)
eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au Mu E)
as(i & j & k & l & Ht & Step & At & Tail).
exists i,j,k,l;split;[exact Ht|];split.
- apply strip_even;[exact G|].
change(halves_to(limbs_value(half_limbs[a;b;c;d])) (limbs_value[i;j;k;l]))in Step.
rewrite Yb0a in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End QaI5.

Module Qcpi.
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
Definition block_index(w:word 64) := (heapEnd / 64 + 1) - ((N.max sourceBase(w2n w)) / 64).
Definition YbUK := heapEnd / 64 + 1 - sourceBase / 64.
Lemma YhLx w : block_index w<=YbUK.
Proof.
unfold block_index,YbUK;apply N.sub_le_mono_l,N.div_le_mono;[discriminate|apply N.le_max_l].
Qed.
Lemma YjMg w : YHs w -> block_index(w+n2w 64)%w < block_index w.
Proof.
intros[low high];unfold block_index,word_add;rewrite w2n_n2w;change(w2n(n2w 64:word 64))with 64.
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change heapEnd with 33806089704 in high;lia).
rewrite !N.max_r by lia.
replace(w2n w+64)with(w2n w+1*64)by lia;rewrite N.div_add by discriminate.
assert(w2n w/64<=heapEnd/64)by(apply N.div_le_mono;lia).
lia.
Qed.
Definition Yald {F} (s:state 64 F) :=
match eval s YEy with Some(Val(Word w))=>block_index w | _=>0 end.
Definition YaFQ f stp := Seq(discard f[stp;YEy]) (Assign Local(strlit "i") (increment(strlit "i") (n2w 64))).
Lemma Yk0F {F} f stp(s t:state 64 F) :
(forall(s u:state 64 F)w,mapped s -> eval s YEy=Some(ValWord w) -> evaluate(discard f[stp;YEy],s)=(None,u) -> YHs w) -> mapped s -> evaluate((YaFQ f stp),s)=(None,t) ->
Yald t<Yald s.
Proof.
intros reads M E;pose proof E as Run;unfold YaFQ in E;destruct(Ya3 _ _ _ _ E)as(u & C & S).
destruct(YxW _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s stp),(eval s YEy)as[actual|]eqn:ptr;try discriminate args.
cbn[YEy local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(YaWb s "p" base idx B I)as A.
pose proof(reads s u _ M A C)as Valid.
pose proof(Yor(strlit "p") (YaFQ f stp)0 eq_refl s base B)as K.
pose proof(Yor(strlit "i") (YaFQ f stp)64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold Yald,YEy;rewrite A,(YaWb _ _ _ _ K Inc),WORD_ADD_ASSOC.
exact(YjMg _ Valid).
Qed.

Definition YdW0 callee(g:exp 64) (body:prog 64) :=
option_map(fun price=>(YI(While g body)+price)*(1+YbUK)) (YdL callee body).
Lemma YfvB {F} f stp g price :
(forall(s u:state 64 F)w,mapped s -> eval s YEy=Some(ValWord w) -> evaluate(discard f[stp;YEy],s)=(None,u) -> YHs w) -> @Ycm F YI(YaFQ f stp)price ->
@Ycm F YI(While g(YaFQ f stp)) (YI(While g(YaFQ f stp))+(YI(While g(YaFQ f stp))+price)*(1+YbUK)).
Proof.
intros reads body s r t k M E good W.
set(loop:=While g(YaFQ f stp)).
eapply N.le_trans with(m:=YI loop+(YI loop+price)*(1+Yald s)).
- eapply(YnI YI g(YaFQ f stp) (fun st n=>mapped st /\ n=1+Yald st)price);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st n v res u[Map ->]_ _ _ Run ok;split.
+ intros j J;exact(body(dec_clock st)res u j Map Run ok J).
+ destruct res as[exit|];[destruct exit|];try lia.
* exfalso;exact(Ya6A(YaFQ f stp)eq_refl _ _ Run).
* exists(1+Yald u);split;[|split;[exact(YP _ _ _ _ Run Map)|reflexivity]].
pose proof(Yk0F f stp(dec_clock st)u reads Map Run)as lt;change(Yald(dec_clock st))with(Yald st)in lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold Yald;destruct(eval s YEy)as[[[w]| | ]|];try apply N.le_0_l;apply YhLx.
Qed.

Lemma Yh0t {F} callee : @Ydk F callee -> @loop_obligations(YdW0 callee)F Y2j.
Proof.
intros env;cbn[Y2j Yh guestFn_sha256 body loop_obligations];repeat split.
intros n Q;unfold YdW0 in Q;change(option_map(fun price=>(YI(While(Cmp NotLower(Var Local(strlit "len")) (Op Add[Var Local(strlit "i");panLang.Const(n2w 64)]))YTQ)+price)*(1+YbUK)) (YdL callee YTQ)=Some n)in Q.
destruct(YdL callee YTQ)as[b|]eqn:B;[|discriminate Q];injection Q as <-.
exact(YfvB "sha256_block" (Var Global(strlit "sha_st")) (Cmp NotLower(Var Local(strlit "len")) (Op Add[Var Local(strlit "i");panLang.Const(n2w 64)]))b(fun s u w=>Ye7j s u _ _ w) (Ye7 _ env _ _ B)).
Qed.
Definition YdWX callee := normal_quote_using(YdW0 callee)callee Y2j.
Lemma Ylau {F} callee n : @Ydk F callee -> YdWX callee=Some n ->
@Ycm F YI Y2j n.
Proof. intros env;apply YAk;[exact env|exact(Yh0t _ env)]. Qed.

Definition sha_work := 470391984224908195826.


Local Opaque Yckp YdWX.
End Qcpi.

Module QcSD.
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
Import QaX Qav QbMz Qml.
Definition YbOH := Yh guestFn_ripemd160_block.
Definition YdTl := Op Add[Var Local(strlit "blk");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 4)]] : exp 64.
Lemma YkSU {F} (s t:state 64 F)w v : memaddrs s=ordinaryDomain -> Ya s(strlit "blk")w ->
evaluate(YbOH,s)=(Some(panSem.Return v),t) -> YHs w.
Proof.
intros D W E;destruct(Classical_Prop.classic(YHs w))as[valid|bad];[exact valid|exfalso].
destruct(returned_decl _ _ _ _ _ _ _ E)as(idx & u & [= <-] & Run & _).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
assert(addr:eval entry YdTl=Some(ValWord w)).
{ unfold entry,YdTl;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W.
change(Some(ValWord(w+n2w 0)%w)=Some(ValWord w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yc0f true entry YdTl w D addr bad)as No.
change(eval entry(LoadByte YdTl)=None)in No.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
match type of Run with context[evaluate(While ?g ?p,?st)] =>set(guard:=g)in *;set(body:=p)in * end.
rewrite(evaluate_eqn(While guard body))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval entry guard=Some(ValWord(n2w 1)))by(unfold entry,guard;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run.
destruct(clock entry=?0);[discriminate Run|].
match type of Run with context[evaluate(body,?st)]=>set(z:=st)in * end.
unfold body at 1 in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Store _ _))in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval z(Op Or ?xs)] =>
assert(Fail:eval z(Op Or xs)=None)by(eapply YcmL;[left;reflexivity|exact No]);
rewrite Fail in Run end.
repeat match type of Run with context[match eval z ?e with _=>_ end]=>destruct(eval z e)as[[[x]| | ]|]end;discriminate Run.
Qed.

Import Qcpi Qa6m Qa0L.
Definition YkSS : FLOOKUP Yi(strlit "ripemd160_block")=
Some([(strlit "hp",One);(strlit "blk",One)],(YbOH,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkSV {F} (s t:state 64 F)stp addr w : mapped s -> eval s addr=Some(ValWord w) ->
evaluate(discard "ripemd160_block" [stp;addr],s)=(None,t) -> YHs w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite V in E;destruct(eval s stp);try discriminate E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YkSS in E;destruct(_ && _)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(YbOH,?entry)] =>
destruct(evaluate(YbOH,entry))as[[exit|]u]eqn:B;[destruct exit|];try discriminate E;
exact(YkSU entry u w _(proj2 M)eq_refl B)end.
Qed.
Definition YkSW callee(g:exp 64) (p:prog 64) := match g with
| Cmp NotLower _ _=>YdW0 callee g p
| _=>match YdL callee p with Some b=>Yagh YI g p b|None=>None end end.


Definition YdTm := Yh guestFn_ripemd160.


Definition YkS4 callee := normal_quote_using(YkSW callee)callee YdTm.







Local Opaque YkS4 Yckp.
End QcSD.

Module Qo9.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import Qrp QbMz QAi QqD Qdn.
Import finite_map.
Import mlstring.
Import string.
Lemma YhlP {F} project key guard body limit price
(next:forall w:word 64,project w<limit -> project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@Ycm F YI body price) :
let p:=While guard body in forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work YI p s=Some k -> k<=YI p+(YI p+price)*(limit-Yuf project s key).
Proof.
intros p s r t k M E good W.
set(rank:=fun st:state 64 F=>limit-Yuf project st key).

eapply(YnI YI guard body(fun st j=>mapped st /\ j=rank st)price);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h Map run ok H).
- destruct(taken _ _ G nz)as(w & word & lt).
pose proof(YhS _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(YvB _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[exact(YP _ _ _ _ run Map)|rewrite(YvB _ _ _ _ delta),next by exact lt;reflexivity].
Qed.

Definition YdXj key bound := Cmp Less(Var Local key) (panLang.Const bound) : exp 64.
Lemma Ylci {F} key sh init bound b q price last :
nested_stride key b=Some 1 -> @Ycm F YI b price -> @Ycm F YI q last ->
let g:=YdXj key bound in @Ycm F YI(Dec key sh(panLang.Const init) (Seq(While g b)q))
(2+(1+((4+(4+price)*(YfG bound-YfG init))+last))).
Proof.
intros stride paid tail g s r t k M E ok W.
refine(Yqr _ _ _ _ _ _ _ _(1+((4+(4+price)*(YfG bound-YfG init))+last))_ E ok W).
intros v[= <-]u o h;set(entry:=set_var key(ValWord init)s).
apply(YGN _ q(4+(4+price)*(YfG bound-YfG init))last entry M);[|exact tail].
assert(V:Ya entry key init)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
intros result final j R nt J.
assert(safe:YfG bound<dimword 64)by(unfold YfG;apply N.mod_lt;discriminate).
pose proof(YhlP YfG key g b(YfG bound)price
(fun w lt=>YTR w 1(YfG bound)lt ltac:(lia))
(fun st v G NZ=>Yape st key(panLang.Const bound)v G NZ)stride paid entry result final j M R nt J)as Cost.
rewrite(YvB _ _ _ _ V)in Cost;exact Cost.
Qed.
Inductive literal_plan : prog 64 -> Type :=
| Priced p : literal_plan p
| BindLocal key sh e q : literal_plan q -> literal_plan(Dec key sh e q)
| CountSigned key sh init bound b q : literal_plan q ->
literal_plan(Dec key sh(panLang.Const init) (Seq(While(YdXj key bound)b)q)).
Fixpoint literal_price callee p(plan:literal_plan p) : option N :=
match plan with
| Priced q=>YdL callee q
| BindLocal _ _ e q tail=>Ylp(1+operand_steps e) (literal_price callee q tail)
| CountSigned key _ init bound b q tail=>match nested_stride key b with
|Some 1=>match YdL callee b,literal_price callee q tail with Some n,Some m=>
Some(2+(1+((4+(4+n)*(YfG bound-YfG init))+m)))|_,_=>None end|_=>None end
end.
Local Opaque YfG YdL nested_stride.
Lemma YeF3 {F} callee : @Ydk F callee -> forall p(plan:literal_plan p)n,
literal_price callee p plan=Some n -> @Ycm F YI p n.
Proof.
intros env p plan;induction plan as[p|key sh e q tail IH|key sh init bound b q tail IH];cbn[literal_price];intros n Q.
- exact(Ye7 _ env p n Q).
- destruct(literal_price callee q tail)as[m|]eqn:S;[|discriminate Q];injection Q as <-.
intros s r t k M E good W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E good W).
intros v V u o h;exact(IH m eq_refl(set_var key v s)o u h M).
- destruct(nested_stride key b)as[[|[x|x|]]|]eqn:step;try discriminate Q.
destruct(YdL callee b)as[a|]eqn:B,(literal_price callee q tail)as[m|];try discriminate Q.
assert(eq:n=2+(1+((4+(4+a)*(YfG bound-YfG init))+m)))by congruence;subst n.
exact(Ylci _ sh _ _ _ q a m step(Ye7 _ env _ _ B) (IH _ eq_refl)).
Qed.

Ltac plan_literal_loops :=
lazymatch goal with
| |- literal_plan(Dec ?key ?sh(panLang.Const ?init) (Seq(While(Cmp Less(Var Local ?key) (panLang.Const ?bound)) ?b) ?q)) =>
refine(CountSigned key sh init bound b q _);plan_literal_loops
| |- literal_plan(Dec ?key ?sh ?e ?q) =>refine(BindLocal key sh e q _);plan_literal_loops
| |- literal_plan ?q=>exact(Priced q)end.
Import QcSD.
Import Ast.
Definition YgXN : literal_plan YbOH.
Proof. unfold YbOH;cbn[QT.Yh guestFn_ripemd160_block body];plan_literal_loops. Defined.

Definition finish_body := QT.Yh guestFn_sha256_finish.
Definition YfYs : literal_plan finish_body.
Proof. unfold finish_body;cbn[QT.Yh guestFn_sha256_finish body];plan_literal_loops. Defined.
Definition Yi0y table := let c:=YaZ table in
(literal_price c YbOH YgXN,literal_price c finish_body YfYs).

Example checked_inner_prices : Yi0y Yckp=(Some 32589,Some 417).
Proof. vm_compute;reflexivity. Qed.
Local Opaque literal_price Yckp.
Definition Ybsk := Yckp |+ (strlit "ripemd160_block",32589) |+ (strlit "sha256_finish",417).
Lemma YcSs {F} : @Ydk F(YaZ Ybsk).
Proof.
unfold Ybsk;apply(YmI _ _[(strlit "stp",One);(strlit "out",One)]finish_body One _).
- apply(YmI _ _[(strlit "hp",One);(strlit "blk",One)]YbOH One _).
+ exact Yel9.
+ vm_compute;reflexivity.
+ exact(YeF3 _ Yel9 _ YgXN _(f_equal fst checked_inner_prices)).
- vm_compute;reflexivity.
- exact(YeF3 _ Yel9 _ YfYs _(f_equal snd checked_inner_prices)).
Qed.
End Qo9.

Module QPo.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import Qrp QbMz QAi QqD Qdn.
Import finite_map.
Import mlstring.
Import string.
Import Qo9 Qcpi QcSD Qut.


Import Qav Qdx QdG QU QbN QAi.
Import Ast.
Lemma YkKn {F} key init bound b q price last :
nested_stride key b=Some 1 -> @Ycm F YI b price -> @Ycm F YI q last ->
let g:=YdXj key bound in @Ycm F YI(Seq(Assign Local key(panLang.Const init)) (Seq(While g b)q))
(1+(2+(1+((4+(4+price)*(YfG bound-YfG init))+last)))).
Proof.
intros stride paid tail g s r t k M E ok W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
set(a:=Assign Local key(panLang.Const init):prog 64)in *.
destruct(evaluate(a,s))as[[exit|]u]eqn:Run.
- injection W as <-;change(1+2<=1+(2+(1+((4+(4+price)*(YfG bound-YfG init))+last))));apply N.add_le_mono_l,N.le_add_r.
- unfold a in Run;destruct(YcU _ _ _ _ Run)as(v & [= <-] & ->).
set(entry:=set_var key(ValWord init)s)in *.
set(loop:=While g b)in *.
destruct(YaQ YI(Seq loop q)entry)as[j Original];pose proof Original as J.
unfold loop in J at 1;rewrite Ybn in J;cbn[work_layer]in J;fold loop in J;rewrite J in W.
change(Some(1+(2+j))=Some k)in W;assert(total:k=1+(2+j))by congruence;rewrite total.
apply N.add_le_mono_l,N.add_le_mono_l.
eapply(YGN loop q(4+(4+price)*(YfG bound-YfG init))last entry M);[|exact tail|exact E|exact ok|exact Original].
assert(local:Ya entry key init)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
intros res final h R nt H;pose proof(YhlP YfG key g b(YfG bound)price
(fun w lt=>YTR w 1(YfG bound)lt ltac:(unfold YfG;pose proof(N.mod_lt(w2n bound+INT_MIN 64) (dimword 64)ltac:(discriminate));lia))
(fun st v G NZ=>Yape st key(panLang.Const bound)v G NZ)stride paid entry res final h M R nt H)as Cost.
rewrite(YvB _ _ _ _ local)in Cost;exact Cost.
Qed.

Import Qdt QT QN QD7 QpN Qa0.
Section HashPlan.
Variable f : string.
Variable stp : exp 64.
Inductive hash_plan : prog 64 -> Type :=
| Ordinary p : hash_plan p
| Scan64 g : hash_plan(While g(YaFQ f stp))
| Concat p q : hash_plan p -> hash_plan q -> hash_plan(Seq p q)
| BindValue key sh e q : hash_plan q -> hash_plan(Dec key sh e q)
| BindResult key sh name args q : hash_plan q -> hash_plan(DecCall key sh name args q)
| ResetCount key init bound b q : hash_plan q ->
hash_plan(Seq(Assign Local key(panLang.Const init)) (Seq(While(YdXj key bound)b)q)).
Fixpoint hash_price c p(plan:hash_plan p) : option N :=
match plan with
| Ordinary q=>YdL c q
| Scan64 g=>let body:=YaFQ f stp in let d:=YI(While g body)in
option_map(fun b=>d+(d+b)*(1+YbUK)) (YdL c body)
| Concat x y leftp rightp=>Ylp 1(Yto(hash_price c x leftp) (hash_price c y rightp))
| BindValue _ _ e q tail=>Ylp(1+operand_steps e) (hash_price c q tail)
| BindResult key sh name args q tail=>Ylp(YI(DecCall key sh name args q)) (Yto(c name) (hash_price c q tail))
| ResetCount key init bound b q tail=>match nested_stride key b with Some 1=>
match YdL c b,hash_price c q tail with Some n,Some m=>Some(1+(2+(1+((4+(4+n)*(YfG bound-YfG init))+m))))|_,_=>None end|_=>None end
end.
Local Opaque YdL YbUK YI YfG.
Lemma Yi0K {F} c : @Ydk F c ->
(forall(s u:state 64 F)w,mapped s -> eval s YEy=Some(ValWord w) -> evaluate(discard f[stp;YEy],s)=(None,u) -> YHs w) ->
forall p(plan:hash_plan p)n,hash_price c p plan=Some n -> @Ycm F YI p n.
Proof.
intros env reads p plan;induction plan as[p|g|p q l IHl rr IHr|key sh e q tail IH|key sh name args q tail IH|key init bound b q tail IH];cbn[hash_price];intros n Q.
- exact(Ye7 _ env _ _ Q).
- destruct(YdL c(YaFQ f stp))as[b|]eqn:B;[|discriminate].
injection Q as <-;exact(YfvB f stp g b reads(Ye7 _ env _ _ B)).
- destruct(hash_price c p l)as[a|],(hash_price c q rr)as[b|];try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;assert(eq:n=1+(a+b))by congruence;subst n.
intros s r t k M;exact(YGN p q a b s M(fun o u j=>IHl _ eq_refl s o u j M) (IHr _ eq_refl)r t k).
- destruct(hash_price c q tail)as[m|];[|discriminate Q];injection Q as <-.
intros s r t k M E ok W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V u o h;exact(IH m eq_refl(set_var key v s)o u h M).
- destruct(c name)as[a|]eqn:A,(hash_price c q tail)as[b|];try discriminate Q.
injection Q as <-;intros s r t k M;refine(YaNr key sh name args q a b s(fun _=>True)M _ _ r t k).
+ intros ps pc rt ls L;split;[|auto];intros o u j;exact(env _ _ _ _ _ L A(set_locals ls(dec_clock s))o u j M).
+ intros u ls Mu _ o z j;exact(IH _ eq_refl(set_locals ls u)o z j Mu).
- destruct(nested_stride key b)as[[|[x|x|]]|]eqn:step;try discriminate Q.
destruct(YdL c b)as[a|]eqn:B,(hash_price c q tail)as[m|];try discriminate Q.
assert(eq:n=1+(2+(1+((4+(4+a)*(YfG bound-YfG init))+m))))by congruence;subst n.
exact(YkKn key init bound b q a m step(Ye7 _ env _ _ B) (IH m eq_refl)).
Qed.
End HashPlan.

Ltac plan_hash :=
lazymatch goal with
| |- hash_plan ?f ?stp(Seq(Assign Local ?key(panLang.Const ?init)) (Seq(While(Cmp Less(Var Local ?key) (panLang.Const ?bound)) ?b) ?q)) =>
refine(ResetCount f stp key init bound b q _);plan_hash
| |- hash_plan ?f ?stp(While ?g _) =>exact(Scan64 f stp g)
| |- hash_plan ?f ?stp(Seq ?p ?q)=>refine(Concat f stp p q _ _);plan_hash
| |- hash_plan ?f ?stp(Dec ?key ?sh ?e ?q)=>refine(BindValue f stp key sh e q _);plan_hash
| |- hash_plan ?f ?stp(DecCall ?key ?sh ?name ?args ?q)=>refine(BindResult f stp key sh name args q _);plan_hash
| |- hash_plan ?f ?stp ?p=>exact(Ordinary f stp p)end.
Definition YgXO : hash_plan "ripemd160_block" (Var Global(strlit "rmd_h"))YdTm.
Proof. unfold YdTm;cbn[Yh guestFn_ripemd160 body];plan_hash. Defined.
Definition YkS3 c:=hash_price _ _ c _ YgXO.

Definition Yi0f table := let c:=YaZ table in(YdWX c,YkS3 c).
Example checked_hash_bodies : Yi0f Ybsk=(Some 10345314629618,Some 22262887733277).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdWX hash_price Ybsk.
Definition hash_seed := Ybsk |+ (strlit "sha256",10345314629618) |+ (strlit "ripemd160",22262887733277).
Lemma Yi0Q {F} : @Ydk F(YaZ hash_seed).
Proof.
set(args:=[(strlit "p",One);(strlit "n",One);(strlit "out",One)]).
unfold hash_seed;apply(YmI _ _ args YdTm One _).
- apply(YmI _ _[(strlit "p",One);(strlit "len",One);(strlit "out",One)]Y2j One _).
+ exact YcSs.
+ vm_compute;reflexivity.
+ exact(@Ylau F _ _ YcSs(f_equal fst checked_hash_bodies)).
- vm_compute;reflexivity.
- exact(@Yi0K "ripemd160_block" (Var Global(strlit "rmd_h"))F(YaZ Ybsk)YcSs(fun s u w=>YkSV s u(Var Global(strlit "rmd_h"))YEy w)_ YgXO _(f_equal snd checked_hash_bodies)).
Qed.
Import QpK QbP.
Definition Yf5U := List.map strlit["pre_sha256";"pre_ripemd160"].
Definition YXI := List.fold_left YtH Yf5U hash_seed.
Lemma YaVR {F} : @Ydk F(YaZ YXI).
Proof.
exact(QbP.YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)Yf5U hash_seed Yi0Q).
Qed.
End QPo.

Module Qu6.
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
Import QPo QdQ Qcpi Qo9.
Import Qdx QAi Qrp QdG QGy.
Lemma Ys3 {F} (s:state 64 F)p q a b :
Qdx.YbV s p a -> (forall u,evaluate(p,s)=(None,u) -> Qdx.YbV u q b) ->
Qdx.YbV s(Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(left _ _ _ L good J);injection W as <-;change(1+j<=1+(a+b));lia.
- destruct(YaQ YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J);pose proof(right u eq_refl _ _ _ E good H).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Definition YdWZ := match Y2j with Seq p _=>p|_=>panLang.Skip end.
Definition Yc9r := match Y2j with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YlaH := (YdL(YaZ Ybsk)YdWZ,YdL(YaZ Ybsk)Yc9r).

Definition Yg6f a loop_work b := 1+(a+(2+(1+(loop_work+b)))).



Example checked_sha_sides : YlaH=(Some 52,Some 6416369620160).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybsk YaZ YdL YdWZ Yc9r.
End Qu6.

Module QaMB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN.
Import QeT Qdx.
Import QaI5 QaJ6 Qb3 QQ QpK Qdn Qb6 QbP Qay Qu6 Qkn.
Definition YaWl :=outer_step guestFn_modinv_bin.
Fixpoint seq_tail(n:nat) (p:prog 64) := match n,p with S i,Seq _ tail=>seq_tail i tail|_,_=>p end.
Definition seq_head(p:prog 64):=match p with Seq head _=>head|_=>p end.
Definition YcQD :=seq_head YaWl.
Definition Yc8s :=seq_head(seq_tail 1 YaWl).
Definition YcEN :=seq_tail 4 YaWl.
Definition u_key:=strlit "u". Definition v_key:=strlit "v".
Definition x1_key:=strlit "x1". Definition x2_key:=strlit "x2".
Lemma YdBw : YaWl=Seq YcQD(Seq Yc8s
(Seq(YacX u_key x1_key) (Seq(YacX v_key x2_key)YcEN))).
Proof. reflexivity. Qed.
Fixpoint guard_returns(p:prog 64) :=match p with If _ a b=>guard_returns a && guard_returns b
| panLang.Return _|panLang.Skip=>true|_=>false end.
Local Opaque evaluate.
Lemma Ybfk {F} p : guard_returns p=true -> forall(s t:state 64 F),
evaluate(p,s)=(None,t) -> t=s.
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- now injection E.
- apply Bool.andb_true_iff in H as[L R];destruct(eval st e)as[[[w]|vs|nm vs]|];try discriminate E.
destruct(negb _);[exact(IHp1 L _ _ E)|exact(IHp2 R _ _ E)].
- destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Definition YjiC :=[strlit "u256_lt";strlit "u256_sub";strlit "u256_add";strlit "mod_sub"].
Definition inverse_table := List.fold_left YtH YjiC YcSh.
Lemma YcpX {F} : @Ydk F(YaZ inverse_table).
Proof. apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)),Yf5g. Qed.
Local Opaque inverse_table YcSh.
Definition Yha1 := (YdL(YaZ inverse_table)YcQD,
YdL(YaZ inverse_table)Yc8s,Yb0b u_key x1_key,Yb0b v_key x2_key,
YdL(YaZ inverse_table)YcEN).
Definition YcUL :=
match Yha1 with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e))))))))
| _=>None end.

Lemma Yjmp {F} key aux(s t:state 64 F)name : other_locals key aux s t ->
name<>key -> name<>aux -> YKF s name -> YKF t name.
Proof. intros K D E(a & b & c & d & V);exists a,b,c,d;unfold YhX;rewrite K by assumption;exact V. Qed.
Theorem YjjF {F} price : YcUL=Some price ->
forall(s:state 64 F),mapped s -> YKF s u_key -> YKF s v_key -> YKF s x1_key ->
YKF s x2_key -> YKF s(strlit "m") -> Qdx.YbV s YaWl price.
Proof.
intros Q s M U V X Y Mod;unfold YcUL,Yha1 in Q.
destruct(YdL _ YcQD)as[a|]eqn:A;[|discriminate Q].
destruct(YdL _ Yc8s)as[b|]eqn:B;[|discriminate Q].
destruct(Yb0b u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(Yb0b v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(YdL _ YcEN)as[e|]eqn:E;[|discriminate Q].
injection Q as <-;rewrite YdBw;apply Ys3.
- intros r t k;exact(@Ye7 F _ YcpX _ _ A s r t k M).
- intros t T;rewrite(Ybfk YcQD eq_refl s t T);apply Ys3.
+ intros r u k;exact(@Ye7 F _ YcpX _ _ B s r u k M).
+ intros u T2;rewrite(Ybfk Yc8s eq_refl s u T2);apply Ys3.
* exact(@Yhle F u_key x1_key _ ltac:(discriminate)ltac:(discriminate)C s M U X Mod).
* intros mid Run;destruct U as(i & j & k & l & Us).
destruct(Yf5c u_key x1_key s mid i j k l ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
(proj1 M)Us X Mod Run)as(i' & j' & k' & l' & Ui & Half & X' & Keep).
pose proof(YP _ _ _ _ Run M)as Mmid.
apply Ys3.
-- apply(@Yhle F v_key x2_key _ ltac:(discriminate)ltac:(discriminate)D mid Mmid).
all:eapply Yjmp;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Ye7 F _ YcpX _ _ E last r t' k0(YP _ _ _ _ R Mmid)).
Qed.
End QaMB.

Module Qaiy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Definition number(v0:v 64)n:=exists a b c d,v0=quad a b c d /\ limbs_value[a;b;c;d]=n.
Definition Yn4 {F} (s:state 64 F)key n:=exists v,FLOOKUP(locals s)key=Some v /\ number v n.
Definition pair_contract {F} fn(pred:N->N->v 64->Prop) := forall(s:state 64 F)k j a b args p ls sh ret t,
code s=Yi -> Yn4 s k a -> Yn4 s j b ->
extra.OPT_MMAP(eval s)[Var Local k;Var Local j]=Some args ->
lookup_code(code s)fn args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) -> pred a b ret.
Definition YcwW :=[(strlit "a",YgM);(strlit "b",YgM)].
Local Opaque Yi evaluate.
Lemma Yd4e {F} fn p sh(pred:N->N->v 64->Prop) : FLOOKUP Yi fn=Some(YcwW,(p,sh)) ->
(forall(entry t:state 64 F)a b c d e f g h ret,
YhX entry(strlit "a") [a;b;c;d] -> YhX entry(strlit "b") [e;f;g;h] ->
evaluate(p,entry)=(Some(panSem.Return ret),t) -> pred(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])ret) ->
@pair_contract F fn pred.
Proof.
intros D spec s k j n m args q ls shape ret t Code(v1 & V1 & a & b & c & d & -> & <-)
(v2 & V2 & e & f & g & h & -> & <-)A L E.
cbn[extra.OPT_MMAP eval]in A;rewrite V1,V2 in A;injection A as <-.
rewrite Code,(YcrU fn(strlit "a") (strlit "b")p sh a b c d e f g h ltac:(discriminate)D)in L.
injection L as <- <- <-;eapply spec;[| |exact E];unfold YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YfgI xs a b c d : packed xs=quad a b c d -> xs=[a;b;c;d].
Proof.
intro H;unfold packed,quad in H;injection H as H.
do 4(destruct xs as[|? xs];[discriminate H|]);destruct xs;injection H;congruence.
Qed.
Lemma Yci6 {F} : @pair_contract F(strlit "u256_lt") (fun a b v=>v=ValWord(YOY(a<?b))).
Proof.
eapply Yd4e with(p:=Yh guestFn_u256_lt)(sh:=One);[vm_compute;reflexivity|].
intros;match goal with A:YhX _ _ _,B:YhX _ _ _,E:evaluate _=_ |- _=>
rewrite(Yhlk _ _ _ _ _ _ _ _ _ A B)in E;now injection E end.
Qed.
Lemma YfbY {F} : @pair_contract F(strlit "u256_sub") (fun a b v=>b<=a -> number v(a-b)).
Proof.
eapply Yd4e with(p:=Yh guestFn_u256_sub)(sh:=YgM);[vm_compute;reflexivity|].
intros entry t a b c d e f g h ret X Y E order.
destruct(YlEV entry t _ _ _ _ _ _ _ _ ret X Y E order)as(rs & Out & Val).
destruct(Yd0t _ _ _ E)as(i & j & k & l & ->).
assert(rs=[i;j;k;l])as -> by(apply YfgI;symmetry;exact Out).
exists i,j,k,l;auto.
Qed.

Import QaI5.
Definition YcEO key other aux aux2 : prog 64 :=
Seq(panLang.Call(Some(Some(Local,key),None)) (strlit "u256_sub") [Var Local key;Var Local other])
(panLang.Call(Some(Some(Local,aux),None)) (strlit "mod_sub") [Var Local aux;Var Local aux2;Var Local(strlit "m")]).
Lemma YfgW {F} (s t:state 64 F)key other aux aux2 a b :
key<>aux -> code s=Yi -> Yn4 s key a -> Yn4 s other b -> b<=a ->
evaluate(YcEO key other aux aux2,s)=(None,t) ->
Yn4 t key(a-b) /\ YKF t aux /\ other_locals key aux s t.
Proof.
intros D C X Y order E;unfold YcEO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[z|]mid]eqn:Sub;[discriminate E|].
destruct(Yauf _ _ _ _ _ Sub)as(args & p & ls & sh & v & u & A & L & B & S).
pose proof(@YfbY F s key other a b args p ls sh v u C X Y A L B order)as Diff.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)as Cm.
destruct(Yauf _ _ _ _ _ E)as(args2 & p2 & ls2 & sh2 & v2 & u2 & A2 & L2 & B2 & S2).
split;[exists v;split;[rewrite S2,S,!FLOOKUP_UPDATE;destruct(decide _);try congruence;destruct(decide _);congruence|exact Diff]|].
split;[exact(YeUQ mid t _ _ _ YjI0 Cm E)|].
intros name K J;rewrite S2,S,!FLOOKUP_UPDATE;destruct(decide _);[congruence|destruct(decide _);congruence].
Qed.
End Qaiy.

Module QaK2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy QaI5.
Definition YaOS {F} (s:state 64 F)a b := Yn4 s u_key a /\ Yn4 s v_key b /\
YKF s x1_key /\ YKF s x2_key /\ YKF s(strlit "m").
Lemma Yay4 {F} (s t:state 64 F)k n : FLOOKUP(locals t)k=FLOOKUP(locals s)k ->
Yn4 s k n -> Yn4 t k n.
Proof. intros Eq(v & V & N);exists v;rewrite Eq;auto. Qed.
Lemma YbRS {F} (s t:state 64 F)k : FLOOKUP(locals t)k=FLOOKUP(locals s)k ->
YKF s k -> YKF t k.
Proof. intros Eq(a & b & c & d & H);exists a,b,c,d;unfold YhX;rewrite Eq;exact H. Qed.
Lemma Yhjr {F} (s t:state 64 F)a b :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
YaOS s a b -> YaOS t a b.
Proof.
intros Loc(U & V & X & Y & M);repeat split;
first[eapply Yay4;[apply Loc;discriminate|eassumption]|eapply YbRS;[apply Loc;discriminate|eassumption]].
Qed.
Definition Ye5G : prog 64 :=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(YcEO u_key v_key x1_key x2_key) (YcEO v_key u_key x2_key x1_key).
Lemma YhlZ : YcEN=DecCall(strlit "ult")One(strlit "u256_lt") [Var Local u_key;Var Local v_key]Ye5G.
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YlGA {F} (s t:state 64 F)a b : code s=Yi ->
YaOS s a b -> N.odd a=true -> N.odd b=true -> evaluate(YcEN,s)=(None,t) ->
exists i j,YaOS t i j /\ Y5J i j<Y5J a b.
Proof.
intros Code I Oa Ob E;rewrite YhlZ in E.
destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & w & u & last & A & L & C & Branch & End).
destruct I as(U & V & X & Y & M).
pose proof(@Yci6 F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YOY(a<?b))) (set_locals(locals s)u))in *.
assert(Mid:YaOS entry a b).
{ eapply(Yhjr s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,YaOS last n m -> YaOS t n m).
{ intros n m;apply Yhjr;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' & V' & X' & Y' & M').
unfold Ye5G in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YOY(a<?b))))by
(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YOY ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YfgW entry last v_key u_key x2_key x1_key b a ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+ eapply Yay4;[apply Keep;discriminate|exact U'].
+ exact New.
+ eapply YbRS;[apply Keep;discriminate|exact X'].
+ exact Coeff.
+ eapply YbRS;[apply Keep;discriminate|exact M'].
+ unfold Y5J;apply N.add_lt_mono_l,YdIk;assumption || lia.
- apply N.ltb_ge in Ord.
destruct(YfgW entry last u_key v_key x1_key x2_key a b ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+ exact New.
+ eapply Yay4;[apply Keep;discriminate|exact V'].
+ exact Coeff.
+ eapply YbRS;[apply Keep;discriminate|exact Y'].
+ eapply YbRS;[apply Keep;discriminate|exact M'].
+ unfold Y5J;apply N.add_lt_mono_r,YdIk;assumption.
Qed.
End QaK2.

Module QaOs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QaI4 QazA.
Local Opaque evaluate.
Lemma Ybnd(a b c r k:word 64) : w2n c<=1 -> word_add_carry a b c=(r,k) ->
w2n k<=1 /\ w2n r+radix*w2n k=w2n a+w2n b+w2n c.
Proof.
intros small;unfold word_add_carry.
assert(cin:(if decide(c=n2w 0)then 0 else 1)=w2n c).
{ destruct(decide(c=n2w 0))as[->|D];[reflexivity|].
assert(w2n c<>0)by(intro Z;apply D;apply word_eq_w2n;exact Z);lia. }
rewrite cin;set(s:=w2n a+w2n b+w2n c).
assert(A:w2n a<radix)by exact(w2n_lt a).
assert(B:w2n b<radix)by exact(w2n_lt b).
change(dimword 64)with radix.
destruct(radix<=?s)eqn:D;intros[= <- <-].
- apply N.leb_le in D;change(1<=1 /\ w2n(n2w s:word 64)+radix*1=s).
rewrite w2n_n2w;change(dimword 64)with radix.
replace(s mod radix)with(s-radix);[lia|apply N.mod_unique with(q:=1);unfold s,radix in *;lia].
- apply N.leb_gt in D;change(0<=1 /\ w2n(n2w s:word 64)+radix*0=s).
rewrite w2n_n2w,N.mod_small by exact D;lia.
Qed.
Theorem Yfnt {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 :
YhX s(strlit "a") [a0;a1;a2;a3] -> YhX s(strlit "b") [b0;b1;b2;b3] ->
exists r0 r1 r2 r3 k,fst(evaluate(Yh guestFn_u256_add_carry,s))=
Some(panSem.Return(packed[r0;r1;r2;r3;k])) /\ w2n k<=1 /\
limbs_value[a0;a1;a2;a3]+limbs_value[b0;b1;b2;b3]=limbs_value[r0;r1;r2;r3]+YSn*w2n k.
Proof.
unfold YhX;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;split;[|destruct(Ybnd a0 b0(n2w 0)r0 k0 ltac:(change(0<=1);lia)L0)as[C0 B0];
destruct(Ybnd _ _ _ _ _ C0 L1)as[C1 B1];
destruct(Ybnd _ _ _ _ _ C1 L2)as[C2 B2];
destruct(Ybnd _ _ _ _ _ C2 L3)as[C3 B3];
split;[exact C3|change(w2n(n2w 0:word 64))with 0 in B0;cbn[limbs_value];unfold radix in *;unfold YSn;change(2^256)with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia]].
cbn[Yh guestFn_u256_add_carry body];fold YaE5.
erewrite(YalV _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YkF|YkF|YkF|exact L0].
erewrite(YalV _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YkF|YkF|YkF|exact L1].
erewrite(YalV _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YkF|YkF|YkF|exact L2].
erewrite(YalV _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YkF|YkF|YkF|exact L3].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP Yayb set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaOs.

Module QaeZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QaI4 QazA.
Local Opaque evaluate.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import asm.

Definition nx:=strlit "x". Definition nn:=strlit "n".
Definition YbP5 k:exp 64:=panLang.Shift ast.Lsr(Var Local nx) (panLang.Const(n2w k)).
Definition YdjH k:prog 64:=If(Cmp NotEqual(YbP5 k) (panLang.Const(n2w 0)))
(Seq(Assign Local nn(Op Add[Var Local nn;panLang.Const(n2w k)])) (Assign Local nx(YbP5 k)))panLang.Skip.
Lemma Yg6F {F} (s:state 64 F)k x : k<64 -> Ya s nx x ->
eval s(YbP5 k)=Some(ValWord(word_lsr x k)).
Proof.
intros L X;cbn[YbP5 eval];unfold Ya in X;rewrite X;change(option_map ValWord(wordLang.word_sh ast.Lsr x(w2n(n2w k:word 64)))=Some(ValWord(word_lsr x k)));unfold wordLang.word_sh;rewrite w2n_n2w.
rewrite N.mod_small by(change(k<18446744073709551616);lia).
change(dimindex 64)with 64;rewrite(proj2(N.leb_gt _ _)L),Bool.andb_false_r;reflexivity.
Qed.
Lemma YddZ {F} (s:state 64 F)key w v:Ya s key w -> is_valid_value s Local key(ValWord v)=true.
Proof. intro W;unfold is_valid_value;cbn[lookup_kvar];unfold Ya in W;rewrite W;apply bool_decide_spec;reflexivity. Qed.
Lemma YhKx {F} (s:state 64 F)k x n : k<64 -> Ya s nx x -> Ya s nn n ->
evaluate(YdjH k,s)=(None,if decide(word_lsr x k=n2w 0)then s
else set_var nx(ValWord(word_lsr x k)) (set_var nn(ValWord(n+n2w k)%w)s)).
Proof.
intros L X Nn;unfold YdjH;rewrite evaluate_eqn;cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual(YbP5 k) (panLang.Const(n2w 0)))=
Some(ValWord(if decide(word_lsr x k=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold(eval s(YbP5 k));rewrite(Yg6F s k x L X).
cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);repeat destruct(decide _);congruence || reflexivity. }
rewrite G;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb];[rewrite evaluate_eqn;reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _));cbn[evaluate_body eval extra.OPT_MMAP];unfold Ya in Nn;rewrite Nn.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
change(match(if is_valid_value s Local nn(ValWord(n+(n2w k+n2w 0))%w)then(None,set_var nn(ValWord(n+(n2w k+n2w 0))%w)s)else(Some(@Error 64),s))with(None,u)=>evaluate(Assign Local nx(YbP5 k),u)|(r,u)=>(r,u)end=(None,set_var nx(ValWord(word_lsr x k)) (set_var nn(ValWord(n+n2w k)%w)s))).
rewrite(proj1 WORD_ADD_0).
rewrite(YddZ s nn _ _ Nn).
set(st:=set_var nn(ValWord(n+n2w k)%w)s).
assert(X':Ya st nx x)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact X).
change(evaluate(Assign Local nx(YbP5 k),st)=(None,set_var nx(ValWord(word_lsr x k))st)).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Yg6F st k x L X'),(YddZ st nx _ _ X');reflexivity.
Qed.
Definition bit_state {F} (s:state 64 F)width :=exists x n,Ya s nx x /\ Ya s nn n /\ w2n x<2^width /\ w2n n+width<=64.
Lemma Yli6 {F} (s:state 64 F)k:0<k<64 -> bit_state s(k+k) ->
exists t,evaluate(YdjH k,s)=(None,t) /\ bit_state t k.
Proof.
intros[P L] (x & n & X & Nn & bound & count);rewrite(YhKx s _ _ _ L X Nn).
rewrite N.pow_add_r in bound;destruct(decide(word_lsr x k=n2w 0))as[Z|NZ];eexists;split;[reflexivity| |reflexivity|].
- exists x,n;repeat split;try assumption;[|lia].
apply(f_equal w2n)in Z;rewrite w2n_lsr in Z;change(w2n x/2^k=0)in Z.
destruct(N.lt_ge_cases(w2n x) (2^k));[assumption|];assert(0<2^k)by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(0<w2n x/2^k)by(apply N.div_str_pos;lia);lia.
- exists(word_lsr x k),(n+n2w k)%w;split;[unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite w2n_lsr;apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact bound]|].
unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite !N.mod_small by lia;lia.
Qed.
Definition bit_return:prog 64:=panLang.Return(Op Add[Var Local nn;Var Local nx]).
Fixpoint bit_stages(ks:list N):prog 64:=match ks with[]=>bit_return|k::rest=>Seq(YdjH k) (bit_stages rest)end.
Lemma YhKu {F} (s t:state 64 F)v:bit_state s 1 -> evaluate(bit_return,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n w<=64.
Proof.
intros(x & n & X & Nn & B & C)E;unfold bit_return in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;
unfold Ya in X,Nn;rewrite X,Nn in E.
change((Some(panSem.Return(ValWord(n+(x+n2w 0))%w)),empty_locals s)=(Some(panSem.Return v),t))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <- _;eexists;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w;change(2^1)with 2 in B;rewrite N.mod_small;[lia|change(w2n n+w2n x<18446744073709551616);lia].
Qed.
Lemma Yli8 {F} (s t:state 64 F)v k ks : 0<k<64 -> bit_state s(k+k) ->
evaluate(bit_stages(k::ks),s)=(Some(panSem.Return v),t) ->
exists u,bit_state u k /\ evaluate(bit_stages ks,u)=(Some(panSem.Return v),t).
Proof.
intros R S E;destruct(Yli6 s k R S)as(u & Step & Post);cbn[bit_stages]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Step in E;eauto.
Qed.
Lemma YhKo {F} (s t:state 64 F)x v:Ya s nx x ->
evaluate(Yh guestFn_bit_length64,s)=(Some(panSem.Return v),t) -> exists w,v=ValWord w /\ w2n w<=64.
Proof.
intros X;change(Yh guestFn_bit_length64)with(Dec nn One(panLang.Const(n2w 0)) (bit_stages[32;16;8;4;2;1])).
rewrite evaluate_eqn;cbn[evaluate_body eval];cbn iota.
set(start:=set_var nn(ValWord(n2w 0))s).
match goal with |- context[bool_decide ?P]=>assert(V:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite V end.
change(set_locals(locals s |+ (nn,ValWord(n2w 0)))s)with start.
destruct(evaluate(bit_stages[32;16;8;4;2;1],start))as[r endst]eqn:E.
change((r,set_locals(res_var(locals endst) (nn,FLOOKUP(locals s)nn))endst)=(Some(panSem.Return v),t) -> exists w,v=ValWord w /\ w2n w<=64);intros[= -> _].
assert(S:bit_state start 64).
{ exists x,(n2w 0);unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;[exact X|exact(w2n_lt x)|reflexivity]. }
let H:=fresh "stages" in rename E into H;
do 6(lazymatch type of H with evaluate(bit_stages(?k::?ks),?st)=_ =>
let u:=fresh "st" in let V:=fresh "bounds" in let R:=fresh "rest" in destruct(Yli8 st endst v k ks ltac:(lia)S H)as(u & V & R);clear S H;rename V into S,R into H end);
exact(YhKu _ _ _ S H).
Qed.
End QaeZ.

Module QaOt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yqi {F} (s:state 64 F)key n:=Ya s(strlit key) (n2w n).
Definition YW3 {F} key n(s:state 64 F):=set_var(strlit key) (ValWord(n2w n))s.
Lemma Ya1z {F} k n(s:state 64 F):Yqi(YW3 k n s)k n.
Proof. unfold Yqi,YW3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaSP {F} k j m n(s:state 64 F):strlit k<>strlit j -> Yqi s j m -> Yqi(YW3 k n s)j m.
Proof. unfold Yqi,YW3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaFs {F} (s:state 64 F)key e old n tail :
Yqi s key old -> eval s e=Some(ValWord(n2w n)) ->
evaluate(Seq(assign key e)tail,s)=evaluate(tail,YW3 key n s).
Proof.
intros V E;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(assign _ _));cbn[assign evaluate_body].
rewrite E,(YddZ s _ _ _ V);reflexivity.
Qed.
Lemma Ycli n:n<base32*base32 -> w2n(n2w n:word 64)=n.
Proof. intros H;rewrite w2n_n2w;apply N.mod_small,H. Qed.
Lemma YeTC {F} (s:state 64 F)x y a b:
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
a<base32*base32 -> b<base32*base32 ->
eval s(product32 x y)=Some(ValWord(n2w(a*b))).
Proof. intros X Y A B;cbn[product32 eval extra.OPT_MMAP];rewrite X,Y;
change(Some(ValWord(word_mul(n2w a:word 64) (n2w b)))=Some(ValWord(n2w(a*b))));unfold word_mul;rewrite !Ycli by assumption;reflexivity. Qed.
Lemma sum_value {F} (s:state 64 F)x y a b:
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
a<base32*base32 -> b<base32*base32 ->
eval s(Op Add[x;y])=Some(ValWord(n2w(a+b))).
Proof. intros X Y A B;cbn[eval extra.OPT_MMAP];rewrite X,Y;change(Some(ValWord((n2w a:word 64)+(n2w b+n2w 0))%w)=Some(ValWord(n2w(a+b))));
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite !Ycli by assumption;reflexivity. Qed.
Lemma Ycr7 {F} (s:state 64 F)e n:eval s e=Some(ValWord(n2w n)) -> n<base32*base32 ->
eval s(low32 e)=Some(ValWord(n2w(YCe n))).
Proof.
intros E Fits;cbn[low32 literal eval extra.OPT_MMAP];rewrite E;
change(Some(ValWord(word_and(n2w n:word 64) (n2w 4294967295)))=Some(ValWord(n2w(YCe n)))).
unfold word_and;rewrite(Ycli n Fits);change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma high_value {F} (s:state 64 F)e n:eval s e=Some(ValWord(n2w n)) -> n<base32*base32 ->
eval s(high32 e)=Some(ValWord(n2w(YXK n))).
Proof.
intros E Fits;cbn[high32 literal eval];rewrite E;change(Some(ValWord(word_lsr(n2w n:word 64)32))=Some(ValWord(n2w(YXK n)))).
f_equal;f_equal;apply word_eq_w2n;rewrite w2n_lsr,(Ycli n Fits);rewrite Ycli;[reflexivity|unfold YXK;apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]].
Qed.
Definition Ycws {F} (s:state 64 F)p l h:=
YW3 "H" (h+YXK p) (YW3 "L" (l+YCe p) (YW3 "pr" p s)).
Theorem Yhxj {F} (s:state 64 F)x y a b old l h tail :
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
a<base32 -> b<base32 -> l<base32*base32 -> h<base32*base32 ->
Yqi s "pr" old -> Yqi s "L" l -> Yqi s "H" h ->
evaluate(List.fold_right(@Seq 64)tail(YcGX x y),s)=
evaluate(tail,Ycws s(a*b)l h).
Proof.
intros X Y A B L H P Lv Hv.
assert(Fits:a*b<base32*base32)by(apply N.mul_lt_mono;assumption).
assert(Low:YCe(a*b)<base32*base32)by(pose proof(Ya56(a*b));unfold base32 in *;lia).
assert(High:YXK(a*b)<base32*base32)by(assert(YXK(a*b)<base32)by(apply N.div_lt_upper_bound;[discriminate|exact Fits]);unfold base32 in *;lia).
cbn[YcGX List.fold_right];rewrite(YaFs _ _ _ _ _ _ P(YeTC _ _ _ _ _ X Y ltac:(unfold base32 in *;lia)ltac:(unfold base32 in *;lia))).
set(s1:=YW3 "pr" (a*b)s).
assert(L1:Yqi s1 "L" l)by(apply YaSP;[discriminate|exact Lv]).
rewrite(YaFs _ _ _ _ _ _ L1(sum_value s1(reg "L")_ l _ L1(Ycr7 s1(reg "pr")_(Ya1z _ _ _)Fits)L Low)).
set(s2:=YW3 "L" (l+YCe(a*b))s1).
assert(H2:Yqi s2 "H" h)by(apply YaSP;[discriminate|apply YaSP;[discriminate|exact Hv]]).
assert(P2:Yqi s2 "pr" (a*b))by(apply YaSP;[discriminate|apply Ya1z]).
rewrite(YaFs _ _ _ _ _ _ H2(sum_value s2(reg "H")_ h _ H2(high_value s2(reg "pr")_ P2 Fits)H High));reflexivity.
Qed.
End QaOt.

Module QbBV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaOt.
Lemma Yhex {F} (s:state 64 F)x y z t a b c d :
eval s x=Some(ValWord(n2w a)) -> eval s y=Some(ValWord(n2w b)) ->
eval s z=Some(ValWord(n2w c)) -> eval s t=Some(ValWord(n2w d)) ->
eval s(Op Add[x;y;z;t])=Some(ValWord(n2w(a+b+c+d))).
Proof.
intros X Y Z T;cbn[eval extra.OPT_MMAP];rewrite X,Y,Z,T.
change(Some(ValWord((n2w a:word 64)+(n2w b+(n2w c+(n2w d+n2w 0))))%w)=Some(ValWord(n2w(a+b+c+d)))).
rewrite(proj1 WORD_ADD_0),!word_add_n2w;replace(a+(b+(c+d)))with(a+b+c+d)by lia;reflexivity.
Qed.
Definition Yb3i {F} (s:state 64 F)factor l h carry:=
let col:=l+carry in let dg:=YCe col in let f:=YaTI col in let pr:=YaGh col in
YW3 "c" (Ya2P l h carry)
(YW3 "col2" (dg+YCe pr) (YW3 "pr" pr
(YW3 factor f(YW3 "dg" dg s)))).
Definition YaLw:=["pr";"L";"H";"col";"col2";"dg";"c"].
Definition YdWl key:=forall j,List.In j YaLw -> strlit key<>strlit j.
Lemma YfWY k:(k<8)%nat -> YdWl(YG3 factors k).
Proof.
intros Bound;do 8(destruct k as[|k];[unfold YdWl,YaLw;cbn[List.In];intros j H;repeat destruct H as[<-|H];discriminate || contradiction|]);lia.
Qed.
Lemma Ygw4 k:(8<=k<15)%nat -> YdWl(YG3 outputs(k-8)).
Proof.
intros Bound;assert(D:(k-8<7)%nat)by lia;generalize(k-8)%nat D;intros n Nn;
do 7(destruct n as[|n];[unfold YdWl,YaLw;cbn[List.In];intros j H;repeat destruct H as[<-|H];discriminate || contradiction|]);lia.
Qed.
Ltac other_key Sep := first[discriminate|apply Sep;unfold YaLw;cbn[List.In];tauto|apply not_eq_sym;apply Sep;unfold YaLw;cbn[List.In];tauto].
Ltac slot Sep := first[assumption|apply Ya1z|apply YaSP;[other_key Sep|slot Sep]].
Theorem YiLb {F} (s:state 64 F)k l h carry oldf oldp oldd old2 tail :
(k<8)%nat -> l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
Yqi s "col" (l+carry) -> Yqi s "H" h -> Yqi s "c" carry ->
Yqi s "pr" oldp -> Yqi s "dg" oldd -> Yqi s "col2" old2 ->
Yqi s(YG3 factors k)oldf ->
evaluate(List.fold_right(@Seq 64)tail(YcQo k),s)=
evaluate(tail,Yb3i s(YG3 factors k)l h carry).
Proof.
intros K L H C Col HH CC Pr Dg Col2 Factor;pose proof(YfWY k K)as Sep.
set(f:=YG3 factors k)in *;set(n:=l+carry)in *.
destruct(Yegm l h carry L H C)as(Fits & Pfit & Sfit & Cout & _).
fold n in Fits,Pfit,Sfit.
assert(DF:YCe n*Ya3d<base32*base32)by(apply N.mul_lt_mono;[apply Ya56|vm_compute;reflexivity]).
assert(Lo:forall x,YCe x<base32*base32)by(intro x;pose proof(Ya56 x);unfold base32 in *;lia).
cbn[YcQo List.fold_right];fold f.
rewrite(YaFs _ _ _ _ _ _ Dg(Ycr7 s(reg "col")n Col Fits)).
set(s1:=YW3 "dg" (YCe n)s).
assert(F1:Yqi s1 f oldf)by(unfold s1;slot Sep).
rewrite(YaFs _ _ _ _ _ _ F1(Ycr7 s1 _ _(YeTC s1(reg "dg") (literal Ya3d)_ _(Ya1z _ _ _)eq_refl(Lo n)ltac:(vm_compute;reflexivity))DF)).
change(YCe(YCe n*Ya3d))with(YaTI n).
set(s2:=YW3 f(YaTI n)s1).
assert(P2:Yqi s2 "pr" oldp)by(unfold s2,s1;slot Sep).
rewrite(YaFs _ _ _ _ _ _ P2(YeTC s2(reg f) (literal 3632069959)_ _(Ya1z _ _ _)eq_refl(Lo _)ltac:(vm_compute;reflexivity))).
change(YaTI n*3632069959)with(YaGh n).
set(s3:=YW3 "pr" (YaGh n)s2).
assert(D3:Yqi s3 "dg" (YCe n))by(unfold s3,s2,s1;slot Sep).
assert(S3:Yqi s3 "col2" old2)by(unfold s3,s2,s1;slot Sep).
rewrite(YaFs _ _ _ _ _ _ S3(sum_value s3(reg "dg")_ _ _ D3(Ycr7 s3(reg "pr")_(Ya1z _ _ _)Pfit) (Lo _) (Lo _))).
set(s4:=YW3 "col2" (YCe n+YCe(YaGh n))s3).
assert(N4:Yqi s4 "col" n)by(unfold s4,s3,s2,s1;slot Sep).
assert(H4:Yqi s4 "H" h)by(unfold s4,s3,s2,s1;slot Sep).
assert(C4:Yqi s4 "c" carry)by(unfold s4,s3,s2,s1;slot Sep).
assert(P4:Yqi s4 "pr" (YaGh n))by(unfold s4,s3;slot Sep).
rewrite(YaFs _ _ _ _ _ _ C4(Yhex s4 _(reg "H")_ _ _ h _ _(high_value s4(reg "col")_ N4 Fits)H4
(high_value s4(reg "col2")_(Ya1z _ _ _)Sfit) (high_value s4(reg "pr")_ P4 Pfit)));reflexivity.
Qed.
Definition Yb0C {F} (s:state 64 F)key l h carry :=
YW3 "c" (Ya2O l h carry) (YW3 key(YCe(l+carry))s).
Theorem YiKZ {F} (s:state 64 F)k l h carry old tail :
(8<=k<15)%nat -> l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
Yqi s "col" (l+carry) -> Yqi s "H" h -> Yqi s "c" carry ->
Yqi s(YG3 outputs(k-8))old ->
evaluate(List.fold_right(@Seq 64)tail(YcQn k),s)=
evaluate(tail,Yb0C s(YG3 outputs(k-8))l h carry).
Proof.
intros K L H C Col HH CC Old;pose proof(Ygw4 k K)as Sep.
set(out:=YG3 outputs(k-8))in *;destruct(Yegm l h carry L H C)as(Fits & _).
cbn[YcQn List.fold_right];fold out.
rewrite(YaFs _ _ _ _ _ _ Old(Ycr7 s(reg "col")_ Col Fits)).
set(u:=YW3 out(YCe(l+carry))s).
assert(Cu:Yqi u "c" carry)by(unfold u;slot Sep).
assert(Nu:Yqi u "col" (l+carry))by(unfold u;slot Sep).
assert(Hu:Yqi u "H" h)by(unfold u;slot Sep).
assert(Div:YXK(l+carry)<base32*base32)by(apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]).
rewrite(YaFs _ _ _ _ _ _ Cu(sum_value u _(reg "H")_ _(high_value u(reg "col")_ Nu Fits)Hu Div ltac:(unfold base32 in *;lia)));reflexivity.
Qed.
Definition YbxQ {F} (s:state 64 F):=YW3 "H" 0(YW3 "L" 0 s).
Lemma YgTS {F} (s:state 64 F)l h tail : Yqi s "L" l -> Yqi s "H" h ->
evaluate(List.fold_right(@Seq 64)tail[assign "L" (literal 0);assign "H" (literal 0)],s)=evaluate(tail,YbxQ s).
Proof.
intros L H;cbn[List.fold_right];rewrite(YaFs _ _(literal 0)_ 0 _ L eq_refl).
assert(U:Yqi(YW3 "L" 0 s) "H" h)by(apply YaSP;[discriminate|exact H]).
rewrite(YaFs _ _(literal 0)_ 0 _ U eq_refl);reflexivity.
Qed.
End QbBV.

Module QaMC.
Import Base.
Import Qas5 QaMc.
Open Scope N_scope.
Definition YuF(ds:list N):=List.fold_right(fun d n=>d+base32*n)0 ds.
Definition YcsW(col:nat) (eligible:nat->nat->bool) (term:nat->nat->N):=
List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then[term i j]else[]) (List.seq 0 8).
Definition Yasb(a b m:list N) (col:nat) :=
YcsW col(fun _ _=>true) (fun i j=>List.nth i a 0 * List.nth j b 0) ++
YcsW col(fun _ j=>negb(Nat.eqb j 0)) (fun i j=>List.nth i m 0 * List.nth j YbUS 0).
Definition YbZF a b m col :=
List.fold_right N.add 0(Yasb a b m col) +
(if Nat.ltb col 8 then List.nth col m 0*3632069959 else 0).
Lemma YiGj a b m : List.length a=8%nat -> List.length b=8%nat -> List.length m=8%nat ->
YuF(List.map(YbZF a b m) (List.seq 0 15))=YuF a*YuF b+YuF m*YgS.
Proof.
intros A B M.
Ltac eight ds len:=do 8(let d:=fresh "digit" in destruct ds as[|d ds];[discriminate len|]);destruct ds;[|discriminate len];clear len.
eight a A;eight b B;eight m M.
cbv[YuF YbZF Yasb YcsW YgS YbUS List.map List.nth List.seq List.flat_map List.fold_right List.app Nat.sub Nat.ltb Nat.leb Nat.eqb negb andb].
ring.
Qed.
 
Inductive carry_trace : list N -> list N -> N -> N -> Prop :=
| trace_done c : carry_trace[] []c c
| trace_digit col digit cols digits c next final :
col+c=digit+base32*next -> carry_trace cols digits next final ->
carry_trace(col::cols) (digit::digits)c final.
Lemma YhVT cols ds c final : carry_trace cols ds c final ->
YuF cols+c=YuF ds+base32^(N.of_nat(List.length ds))*final.
Proof.
intro H;induction H.
- cbn[YuF List.fold_right List.length N.of_nat N.pow];lia.
- change(col+base32*YuF cols+c=digit+base32*YuF digits+base32^N.of_nat(S(List.length digits))*final).
rewrite Nat2N.inj_succ,N.pow_succ_r';nia.
Qed.
Lemma YevF a b m outputs final :
List.length a=8%nat -> List.length b=8%nat -> List.length m=8%nat -> List.length outputs=7%nat ->
carry_trace(List.map(YbZF a b m) (List.seq 0 15)) (List.repeat 0 8 ++ outputs)0 final ->
YuF a*YuF b+YuF m*YgS=(base32^8)*(YuF outputs+base32^7*final).
Proof.
intros A B M U T;pose proof(YhVT _ _ _ _ T)as H.
rewrite(YiGj _ _ _ A B M),N.add_0_r,List.length_app,U in H.
change(YuF a*YuF b+YuF m*YgS=
0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*YuF outputs)))))))+base32^15*final)in H.
rewrite H;change(base32^15)with 3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176. change(base32^8)with 115792089237316195423570985008687907853269984665640564039457584007913129639936. change(base32^7)with 26959946667150639794667015087019630673637144422540572481103610249216. change base32 with 4294967296;ring.
Qed.
Definition YbEo a b m k carry :=
let '(l,h):=column_parts(Yasb a b m k)in
if Nat.ltb k 8 then(YaTI(l+carry),0,Ya2P l h carry)
else(0,YCe(l+carry),Ya2O l h carry).
Lemma YhjZ a b m k carry f d next :
YbEo a b m k carry=(f,d,next) ->
(Nat.ltb k 8=true -> List.nth k m 0=f) ->
YbZF a b m k+carry=d+base32*next.
Proof.
unfold YbEo,YbZF;pose proof(Yh6o(Yasb a b m k))as Parts;
destruct(column_parts _)as[l h];rewrite Parts.
destruct(Nat.ltb k 8)eqn:K;intros[= <- <- <-]Factor.
- rewrite(Factor eq_refl);pose proof(YjzL l h carry);unfold YaGh in H;lia.
- rewrite N.add_0_r;apply Yi3U.
Qed.
Definition YAi:=base32^8.
Definition YaTJ x:=if x <? YgS then x else x-YgS.
Theorem YjPm a b m u :
a<YgS -> b<YgS -> m<YAi ->
a*b+m*YgS=YAi*u ->
YaTJ u<YgS /\
(YAi*YaTJ u)mod YgS=(a*b)mod YgS.
Proof.
intros A B M Eq.
assert(P:YgS<YAi)by(vm_compute;reflexivity).
assert(U:u<2*YgS).
{ assert(a*b<YgS*YgS)by(apply N.mul_lt_mono;assumption).
assert(m*YgS<YAi*YgS)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert(YgS*YgS<=YAi*YgS)by(apply N.mul_le_mono_r;lia).
nia. }
pose proof(f_equal(fun n=>n mod YgS)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
unfold YaTJ;destruct(N.ltb_spec u YgS)as[Lt|Ge];[auto|].
split;[lia|];replace(YAi*u)with(YAi*(u-YgS)+YAi*YgS)in Cong by nia.
rewrite N.Div0.mod_add in Cong;auto.
Qed.
End QaMC.

Module QcBn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaOt QbBV.
Definition YbiF:=["pr";"L";"H"].
Definition Yb6Q {F} (s u:state 64 F):=forall name n,~List.In name YbiF ->
Yqi s name n -> Yqi u name n.
Definition Ye9T {F} (s:state 64 F) (e:exp 64)n:=forall u,Yb6Q s u -> eval u e=Some(ValWord(n2w n)).
Lemma Ye9V {F} (s:state 64 F)name n:~List.In name YbiF -> Yqi s name n -> Ye9T s(reg name)n.
Proof. intros Sep V u P;apply(P name n Sep V). Qed.


Lemma Ykh1 {F} (s:state 64 F)p l h : Yb6Q s(Ycws s p l h).
Proof. intros name n Sep V;unfold Ycws;do 3(apply YaSP;[intro Eq;apply Sep;injection Eq as <-;unfold YbiF;cbn[List.In];tauto|]);exact V. Qed.
Definition YdcB {F} (s:state 64 F) (xy:exp 64*exp 64)p:=
exists a b,p=a*b /\ a<base32 /\ b<base32 /\ Ye9T s(fst xy)a /\ Ye9T s(snd xy)b.
Definition YeTz(terms:list(exp 64*exp 64)):=List.flat_map(fun xy=>YcGX(fst xy) (snd xy))terms.
Lemma YjDM {F} (s u:state 64 F)terms ps:Yb6Q s u ->
List.Forall2(YdcB s)terms ps -> List.Forall2(YdcB u)terms ps.
Proof.
intros P H;induction H as[|xy p terms ps(a & b & -> & A & B & X & Y)R IH];constructor;[|exact IH].
exists a,b;repeat split;try assumption.
all:intros t T;first[apply X|apply Y];intros k n Sep V;apply T;[exact Sep|apply P;assumption].
Qed.
Theorem Ykh2 {F} (s:state 64 F)terms ps l h old :
List.Forall2(YdcB s)terms ps ->
l+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->
h+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->
Yqi s "L" l -> Yqi s "H" h -> Yqi s "pr" old ->
let '(dl,dh):=column_parts ps in exists u pr,
Yqi u "L" (l+dl) /\ Yqi u "H" (h+dh) /\ Yqi u "pr" pr /\
Yb6Q s u /\ forall tail,evaluate(List.fold_right(@Seq 64)tail(YeTz terms),s)=evaluate(tail,u).
Proof.
revert s ps l h old;induction terms as[|[x y]terms IH];intros s ps l h old H Lcap Hcap Lv Hv Pv.
- inversion H;subst;cbn[column_parts];rewrite !N.add_0_r;exists s,old;repeat split;try assumption;try reflexivity;intros k n Sep;auto.
- inversion H as[|xy p ts rest Match M];subst.
destruct Match as(a & b & -> & A & B & X & Y).
cbn[fst snd]in X,Y.
cbn[List.length]in Lcap,Hcap;rewrite Nat2N.inj_succ in Lcap,Hcap.
assert(Fits:a*b<base32*base32)by(apply N.mul_lt_mono;assumption).
assert(LB:YCe(a*b)<base32)by apply Ya56.
assert(HB:YXK(a*b)<base32)by(apply N.div_lt_upper_bound;[discriminate|exact Fits]).
set(u:=Ycws s(a*b)l h);assert(P:Yb6Q s u)by apply Ykh1.
assert(PL:Yqi u "L" (l+YCe(a*b)))by(unfold u,Ycws;apply YaSP;[discriminate|apply Ya1z]).
assert(PH:Yqi u "H" (h+YXK(a*b)))by apply Ya1z.
assert(PP:Yqi u "pr" (a*b))by(unfold u,Ycws;do 2(apply YaSP;[discriminate|]);apply Ya1z).
pose proof(IH u rest(l+YCe(a*b)) (h+YXK(a*b)) (a*b) (YjDM s u terms rest P M)ltac:(unfold base32 in *;lia)ltac:(unfold base32 in *;lia)PL PH PP)as Tail.
cbn[column_parts];destruct(column_parts rest)as[dl dh];destruct Tail as(z & pr & ZL & ZH & ZP & Keep & Run).
exists z,pr;rewrite !N.add_assoc;repeat split;try assumption.
+ intros key n Sep V;apply Keep;[exact Sep|apply P;assumption].
+ intro tail;unfold YeTz;cbn[List.flat_map fst snd];rewrite List.fold_right_app.
rewrite(@Yhxj F s x y a b old l h _(X s ltac:(intros k n Sep V;exact V)) (Y s ltac:(intros k n Sep V;exact V))A B ltac:(unfold base32 in *;lia)ltac:(unfold base32 in *;lia)Pv Lv Hv).
apply Run.
Qed.
End QcBn.

Module QaQg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaOt QbBV.
Import QaMC QcBn.
Definition Ycpl col(eligible:nat->nat->bool):=
List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then[(i,j)]else[]) (List.seq 0 8).
Definition YeMH col:=
List.map(fun ij=>let '(i,j):=ij in(reg(YG3 input_a i),reg(YG3 input_b j))) (Ycpl col(fun _ _=>true)) ++
List.map(fun ij=>let '(i,j):=ij in(reg(YG3 factors i),literal(List.nth j YbUS 0))) (Ycpl col(fun _ j=>negb(Nat.eqb j 0))).
Lemma Yh0d k : (k<15)%nat -> YeTD k++YejR k=YeTz(YeMH k).
Proof. intros K;do 15(destruct k as[|k];[reflexivity|]);lia. Qed.
Lemma Ygq5 k eligible term : YcsW k eligible term=
List.map(fun ij=>term(fst ij) (snd ij)) (Ycpl k eligible).
Proof.
unfold YcsW,Ycpl;generalize(List.seq 0 8);intros ids;induction ids as[|i ids IH];[reflexivity|].
cbn[List.flat_map];rewrite IH;destruct(_ && _)%bool;reflexivity.
Qed.
Lemma YjaQ k eligible i j :
List.In(i,j) (Ycpl k eligible) -> (i<8 /\ j<8 /\ i+j=k)%nat /\ eligible i j=true.
Proof.
unfold Ycpl;intros I;apply List.in_flat_map in I as(x & X & In);apply List.in_seq in X;cbn beta zeta in In.
destruct(Nat.leb x k && Nat.ltb(k-x)8 && eligible x(k-x)%nat)%bool eqn:G;[|contradiction].
destruct In as[Eq|[]];injection Eq as <- <-;apply Bool.andb_true_iff in G as[G H];apply Bool.andb_true_iff in G as[G J].
apply Nat.leb_le in G;apply Nat.ltb_lt in J;split;[lia|exact H].
Qed.
Definition Yags {F} (s:state 64 F)keys digits used:=forall i,(i<used)%nat ->
Yqi s(YG3 keys i) (List.nth i digits 0) /\ List.nth i digits 0<base32.
Lemma YeBa k : (k<8)%nat -> ~List.In(YG3 input_a k)YbiF /\
~List.In(YG3 input_b k)YbiF /\ ~List.In(YG3 factors k)YbiF.
Proof.
intro K;do 8(destruct k as[|k];[vm_compute;intuition discriminate|]);lia.
Qed.
Lemma YjBq {A B C:Type} (xs:list A) (f:A->B) (g:A->C) (rel:B->C->Prop):
(forall x,List.In x xs -> rel(f x) (g x)) -> List.Forall2 rel(List.map f xs) (List.map g xs).
Proof.
induction xs;intros P;constructor;[apply P;left;reflexivity|apply IHxs;intros x X;apply P;right;exact X].
Qed.
Lemma YfCo {F} (s:state 64 F)k a b m :
Yags s input_a a 8 -> Yags s input_b b 8 -> Yags s factors m(Nat.min k 8) ->
List.Forall2(YdcB s) (YeMH k) (Yasb a b m k).
Proof.
intros A B M;unfold YeMH,Yasb;rewrite !Ygq5;apply List.Forall2_app;apply YjBq;intros[i j]I;
destruct(YjaQ _ _ _ _ I)as[(Li & Lj & Sum)E];cbn[fst snd].
- destruct(A i Li)as[Ai As];destruct(B j Lj)as[Bj Bs];exists(List.nth i a 0),(List.nth j b 0);repeat split;try assumption.
+ apply Ye9V;[exact(proj1(YeBa i Li))|exact Ai].
+ apply Ye9V;[exact(proj1(proj2(YeBa j Lj)))|exact Bj].
- apply Bool.negb_true_iff,Nat.eqb_neq in E;destruct(M i ltac:(lia))as[Mi Ms].
assert(P:List.nth j YbUS 0<base32)by(do 8(destruct j as[|j];[vm_compute;reflexivity|]);lia).
exists(List.nth i m 0),(List.nth j YbUS 0);repeat split;try assumption.
+ apply Ye9V;[exact(proj2(proj2(YeBa i Li)))|exact Mi].
Qed.
Lemma YgZy a b m k : (k<15)%nat -> (List.length(Yasb a b m k)<=15)%nat.
Proof.
intros K;unfold Yasb;rewrite !Ygq5,List.length_app,!List.length_map.
do 15(destruct k as[|k];[vm_compute;lia|]);lia.
Qed.
Theorem YiZf {F} (s:state 64 F)k a b m old :
(k<15)%nat -> Yags s input_a a 8 -> Yags s input_b b 8 -> Yags s factors m(Nat.min k 8) ->
Yqi s "L" 0 -> Yqi s "H" 0 -> Yqi s "pr" old ->
let '(l,h):=column_parts(Yasb a b m k)in exists u pr,
Yqi u "L" l /\ Yqi u "H" h /\ Yqi u "pr" pr /\ Yb6Q s u /\
forall tail,evaluate(List.fold_right(@Seq 64)tail(YeTD k++YejR k),s)=evaluate(tail,u).
Proof.
intros K A B M L H P;rewrite(Yh0d k K).
pose proof(YgZy a b m k K)as Size.
assert(Fits:0+N.of_nat(List.length(Yasb a b m k))*(base32-1)<base32*base32)by(unfold base32;lia).
exact(Ykh2 s _ _ 0 0 old(YfCo s k a b m A B M)Fits Fits L H P).
Qed.
End QaQg.

Module Qb7S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaOt QbBV.
Import QaMC QcBn.
Import QaQg.
Definition YaKh k:=if Nat.ltb k 8 then YG3 factors k else YG3 outputs(k-8).
Definition YciQ:=YaLw++factors++outputs.
Definition ready {F} (s:state 64 F):=forall key,List.In key YciQ -> exists n,Yqi s key n.
Lemma YeXo {F} (s:state 64 F)k n : ready s -> ready(YW3 k n s).
Proof.
intros R key I;destruct(decide(strlit k=strlit key))as[Eq|Sep].
- injection Eq as ->;exists n;apply Ya1z.
- destruct(R _ I)as[v V];exists v;apply YaSP;assumption.
Qed.
Lemma Ykx0 {F} (s u:state 64 F)l h pr:ready s -> Yb6Q s u ->
Yqi u "L" l -> Yqi u "H" h -> Yqi u "pr" pr -> ready u.
Proof.
intros R P L H Pr k I;destruct(in_dec(fun a b:string=>decide(a=b))k YbiF)as[T|T].
- destruct T as[<-|[<-|[<-|[]]]];eauto.
- destruct(R k I)as[v V];exists v;exact(P k v T V).
Qed.
Lemma YkLM k : (k<15)%nat -> List.In(YaKh k)YciQ.
Proof. intros K;do 15(destruct k as[|k];[unfold YaKh,YciQ,YaLw,outputs,factors,YG3;cbn;tauto|]);lia. Qed.
Definition YgGb {F} (s u:state 64 F)k:=forall name n,
~List.In name YaLw -> strlit(YaKh k)<>strlit name ->
Yqi s name n -> Yqi u name n.
Lemma Ykib {F} (s:state 64 F)ts ps:List.Forall2(YdcB s)ts ps ->
List.Forall(fun p=>p<base32*base32)ps.
Proof. intros R;induction R as[|xy p ts ps(a & b & -> & A & B & _)R IH];constructor;[apply N.mul_lt_mono;assumption|exact IH]. Qed.
Definition Ybyj {F} (s u:state 64 F) (ops:list(prog 64)):=forall tail,evaluate(List.fold_right(@Seq 64)tail ops,s)=evaluate(tail,u).
Definition YbEn {F} (s u:state 64 F)k digit carry:=
ready u /\ Yqi u "L" 0 /\ Yqi u "H" 0 /\ Yqi u "c" carry /\
Yqi u(YaKh k)digit /\ YgGb s u k.
Ltac declared := unfold YciQ,YaLw;cbn[List.app List.In];tauto.
Ltac preserve_named Nkey := repeat first[assumption|apply YaSP;[first[assumption|let E:=fresh in intro E;injection E as <-;apply Nkey;unfold YaLw;cbn[List.In];tauto]|]].
Lemma Yh6n {F} (s:state 64 F)k l h carry :
(k<15)%nat -> l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
ready s -> Yqi s "L" l -> Yqi s "H" h -> Yqi s "c" carry ->
let low:=Nat.ltb k 8 in let digit:=if low then YaTI(l+carry)else YCe(l+carry)in
let next:=if low then Ya2P l h carry else Ya2O l h carry in
exists u,YbEn s u k digit next /\
Ybyj s u([assign "col" (Op Add[reg "L";reg "c"])]++
(if low then YcQo k else YcQn k)++[assign "L" (literal 0);assign "H" (literal 0)]).
Proof.
intros K L H C R Lv Hv Cv low digit next.
destruct(R "col" ltac:(declared))as[old Old].
set(mid:=YW3 "col" (l+carry)s).
assert(MC:Yqi mid "col" (l+carry))by apply Ya1z.
assert(MH:Yqi mid "H" h)by(apply YaSP;[discriminate|exact Hv]).
assert(Mcarry:Yqi mid "c" carry)by(apply YaSP;[discriminate|exact Cv]).
assert(Rm:ready mid)by(apply YeXo,R).
destruct(Rm(YaKh k) (YkLM _ K))as[o O].
unfold YaKh in O;unfold digit,next,low;destruct(Nat.ltb_spec k 8)as[Below|Above].
- assert(Case:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia).
set(f:=YG3 factors k)in *;pose proof(YfWY k Below)as Sep;fold f in Sep.
destruct(Rm "pr" ltac:(declared))as[pr Pr];destruct(Rm "dg" ltac:(declared))as[dg Dg];destruct(Rm "col2" ltac:(declared))as[n2 S2].
set(z:=Yb3i mid f l h carry);exists(YbxQ z).
assert(ZL:Yqi z "L" l)by(unfold z,Yb3i,mid;slot Sep).
assert(ZH:Yqi z "H" h)by(unfold z,Yb3i,mid;slot Sep).
split.
+ unfold YbEn,YaKh;rewrite Case;fold f;split;[unfold YbxQ,z,Yb3i;repeat apply YeXo;exact R|].
repeat split;try solve[unfold YbxQ,z,Yb3i;slot Sep].
intros name n Nkey Diff V;unfold YaKh in Diff;rewrite Case in Diff;fold f in Diff;unfold YbxQ,z,Yb3i,mid;preserve_named Nkey.
+ intro tail;cbn[List.app List.fold_right];rewrite(YaFs _ _ _ _ _ _ Old(sum_value s(reg "L") (reg "c")_ _ Lv Cv ltac:(unfold base32 in *;lia)ltac:(unfold base32 in *;lia))).
fold mid;rewrite List.fold_right_app,(YiLb mid k l h carry o pr dg n2 _ Below L H C MC MH Mcarry Pr Dg S2 O).
exact(YgTS z l h tail ZL ZH).
- assert(Case:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia).
set(f:=YG3 outputs(k-8))in *;pose proof(Ygw4 k ltac:(lia))as Sep;fold f in Sep.
set(z:=Yb0C mid f l h carry);exists(YbxQ z).
assert(ZL:Yqi z "L" l)by(unfold z,Yb0C,mid;slot Sep).
assert(ZH:Yqi z "H" h)by(unfold z,Yb0C,mid;slot Sep).
split.
+ unfold YbEn,YaKh;rewrite Case;fold f;split;[unfold YbxQ,z,Yb0C;repeat apply YeXo;exact R|].
repeat split;try solve[unfold YbxQ,z,Yb0C;slot Sep].
intros name n Nkey Diff V;unfold YaKh in Diff;rewrite Case in Diff;fold f in Diff;unfold YbxQ,z,Yb0C,mid;preserve_named Nkey.
+ intro tail;cbn[List.app List.fold_right];rewrite(YaFs _ _ _ _ _ _ Old(sum_value s(reg "L") (reg "c")_ _ Lv Cv ltac:(unfold base32 in *;lia)ltac:(unfold base32 in *;lia))).
fold mid;rewrite List.fold_right_app,(YiKZ mid k l h carry o _ ltac:(lia)L H C MC MH Mcarry O).
exact(YgTS z l h tail ZL ZH).
Qed.
Lemma YjPp name:~List.In name YaLw -> ~List.In name YbiF.
Proof. unfold YaLw,YbiF;cbn[List.In];tauto. Qed.
Theorem Yf41 {F} (s:state 64 F)k a b m carry :
(k<15)%nat -> Yags s input_a a 8 -> Yags s input_b b 8 -> Yags s factors m(Nat.min k 8) ->
ready s -> Yqi s "L" 0 -> Yqi s "H" 0 -> Yqi s "c" carry -> carry<32*base32 ->
let '(f,d,next):=YbEo a b m k carry in exists t,
YbEn s t k(if Nat.ltb k 8 then f else d)next /\ next<32*base32 /\
(if Nat.ltb k 8 then f else d)<base32 /\ Ybyj s t(YciP k).
Proof.
intros K A B M R Lv Hv C Small;destruct(R "pr" ltac:(declared))as[old Old].
pose proof(YiZf s k a b m old K A B M Lv Hv Old)as Row.
pose proof(Yh6p _(Ykib s _ _(YfCo s k a b m A B M)))as Bounds.
unfold YbEo;destruct(column_parts _)as[l h].
destruct Row as(u & pr & UL & UH & UP & Keep & Run);destruct Bounds as[L H].
pose proof(YgZy a b m k K)as Size.
assert(Lmax:l<=15*(base32-1))by(unfold base32 in *;lia).
assert(Hmax:h<=15*(base32-1))by(unfold base32 in *;lia).
assert(Cu:Yqi u "c" carry)by(apply Keep;[unfold YbiF;cbn[List.In];intuition discriminate|exact C]).
destruct(Yh6n u k l h carry K Lmax Hmax Small(Ykx0 s u l h pr R Keep UL UH UP)UL UH Cu)as(t & Exit & End).
destruct Exit as(Ready & Lt & Ht & Ct & Digit & Frame).
destruct(Yegm l h carry Lmax Hmax Small)as(_ & _ & _ & Lo & Hi).
assert(Both:Ybyj s t(YciP k)).
{ intro tail;unfold YciP;rewrite List.fold_right_app,List.fold_right_app.
pose proof(Run(List.fold_right(@Seq 64)tail
([assign "col" (Op Add[reg "L";reg "c"])]++(if Nat.ltb k 8 then YcQo k else YcQn k)++[assign "L" (literal 0);assign "H" (literal 0)])))as Start.
rewrite List.fold_right_app in Start;rewrite Start;apply End. }
assert(Protect:YgGb s t k)by(intros key n X Y V;apply Frame;[exact X|exact Y|apply Keep;[apply YjPp,X|exact V]]).
destruct(Nat.ltb k 8);exists t;unfold YbEn;repeat split;try assumption;apply Ya56.
Qed.
End Qb7S.

Module QaOu.
Import Base.
Import Qas5 QaMc QaMC.
Open Scope N_scope.
Fixpoint lower_columns a b(k count:nat) (prefix:list N)carry : list N*N :=
match count with O=>(prefix,carry) | S more=>
let '(l,h):=column_parts(Yasb a b prefix k)in
lower_columns a b(S k)more(prefix++[YaTI(l+carry)]) (Ya2P l h carry)end.
Fixpoint upper_columns a b m(k count:nat)carry : list N*N :=
match count with O=>([],carry) | S more=>
let '(l,h):=column_parts(Yasb a b m k)in
let '(digits,last):=upper_columns a b m(S k)more(Ya2O l h carry)in
(YCe(l+carry)::digits,last)end.
Lemma Ykia a b prefix k more : List.length prefix=k ->
Yasb a b(prefix++more)k=Yasb a b prefix k.
Proof.
intro Len;unfold Yasb;f_equal;unfold YcsW.
apply List.flat_map_ext;intros i.
destruct(Nat.leb i k && Nat.ltb(k-i)8 && negb(Nat.eqb(k-i)0))%bool eqn:Take;[|reflexivity].
apply Bool.andb_true_iff in Take as[_ P];apply Bool.negb_true_iff,Nat.eqb_neq in P.
rewrite List.app_nth1 by lia;reflexivity.
Qed.
Lemma YeH1 a b count k prefix carry m final :
List.length prefix=k -> (k+count<=8)%nat ->
lower_columns a b k count prefix carry=(m,final) ->
exists suffix,m=prefix++suffix /\ List.length suffix=count /\ List.Forall(fun x=>x<base32)suffix /\
carry_trace(List.map(YbZF a b m) (List.seq k count)) (List.repeat 0 count)carry final.
Proof.
revert k prefix carry;induction count as[|count IH];intros k prefix carry Len Bound E.
- injection E as -> ->;exists[];rewrite List.app_nil_r;repeat split;constructor.
- cbn[lower_columns]in E;destruct(column_parts(Yasb a b prefix k))as[l h]eqn:Parts.
set(f:=YaTI(l+carry))in *.
destruct(IH(S k) (prefix++[f]) (Ya2P l h carry)ltac:(rewrite List.length_app,Len;cbn;lia)ltac:(lia)E)
as(rest & M & Size & Small & Tail).
assert(Eq:m=prefix++(f::rest))by(rewrite M,<-List.app_assoc;reflexivity).
exists(f::rest);split;[exact Eq|];split;[cbn;congruence|];split.
+ constructor;[apply Ya56|exact Small].
+ cbn[List.seq List.map List.repeat];eapply trace_digit;[|exact Tail].
eapply(YhjZ a b m k carry f 0(Ya2P l h carry)).
* unfold YbEo;rewrite Eq,Ykia by exact Len;rewrite Parts.
assert(K:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia);rewrite K;reflexivity.
* intros _;rewrite Eq,List.app_nth2 by lia;replace(k-List.length prefix)%nat with O by lia;reflexivity.
Qed.
Lemma YfgY a b m count k carry ds final :
(8<=k)%nat -> upper_columns a b m k count carry=(ds,final) ->
List.length ds=count /\ carry_trace(List.map(YbZF a b m) (List.seq k count))ds carry final.
Proof.
revert k carry ds final;induction count as[|count IH];intros k carry ds final Bound E.
- injection E as <- <-;split;[reflexivity|constructor].
- cbn[upper_columns]in E;destruct(column_parts(Yasb a b m k))as[l h]eqn:P.
destruct(upper_columns a b m(S k)count(Ya2O l h carry))as[tail last]eqn:T;injection E as <- <-.
destruct(IH(S k) (Ya2O l h carry)tail last ltac:(lia)T)as[Len Trace];split;[cbn;congruence|].
cbn[List.seq List.map];eapply trace_digit;[|exact Trace].
eapply(YhjZ a b m k carry 0);assert(K:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia).
+ unfold YbEo;rewrite P,K;reflexivity.
+ congruence.
Qed.
Lemma YfeF a b c d x y z : carry_trace a b x y -> carry_trace c d y z -> carry_trace(a++c) (b++d)x z.
Proof. intros H;induction H;intros T;[exact T|cbn;econstructor;eauto]. Qed.
Lemma Yeoz ds : List.Forall(fun x=>x<base32)ds -> YuF ds<base32^N.of_nat(List.length ds).
Proof. intros H;induction H;[reflexivity|];change(x+base32*YuF l<base32^N.of_nat(S(List.length l)));rewrite Nat2N.inj_succ,N.pow_succ_r';unfold base32 in *;lia. Qed.
Definition YaCw a b :=
let '(m,c):=lower_columns a b 0 8[]0 in let '(ds,last):=upper_columns a b m 8 7 c in
YaTJ(YuF ds+base32^7*last).
Theorem YjJs a b :
List.length a=8%nat -> List.length b=8%nat -> YuF a<YgS -> YuF b<YgS ->
YaCw a b<YgS /\
(YAi*YaCw a b)mod YgS=(YuF a*YuF b)mod YgS.
Proof.
intros A B Ra Rb;unfold YaCw.
destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U.
destruct(YeH1 a b 8 0[]0 m c eq_refl ltac:(lia)L)as(suffix & -> & Size & Small & T).
destruct(YfgY a b([]++suffix)7 8 c ds last ltac:(lia)U)as[Len Trace].
apply(YjPm _ _(YuF suffix)_ Ra Rb).
- pose proof(Yeoz _ Small)as Bound;rewrite Size in Bound;exact Bound.
- eapply(YevF _ _ suffix _ _ A B Size Len).
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YfeF;[exact T|exact Trace].
Qed.
End QaOu.

Module QaRz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaOt QbBV.
Import QaMC QcBn.
Import QaQg.
Import Qb7S QaOu.
Definition produced:=factors++outputs.
Definition YeQj k:=List.firstn k produced.
Definition YbiH k:=input_a++input_b++YeQj k.
Definition YgHy k :=
List.forallb(fun name=>negb(existsb(fun temp=>bool_decide(name=temp))YaLw) &&
negb(bool_decide(strlit(YaKh k)=strlit name))) (YbiH k).
Lemma Ykjc : List.forallb YgHy(List.seq 0 15)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeDh {F} (s u:state 64 F)k digit carry name n :
(k<15)%nat -> List.In name(YbiH k) -> YbEn s u k digit carry ->
Yqi s name n -> Yqi u name n.
Proof.
intros K I(_ & _ & _ & _ & _ & Frame);apply Frame.
all:pose proof Ykjc as H;apply List.forallb_forall with(x:=k)in H;[|apply List.in_seq;lia];
unfold YgHy in H;apply List.forallb_forall with(x:=name)in H;[|exact I];apply Bool.andb_true_iff in H as[T D].
- intro Bad;apply Bool.negb_true_iff in T.
assert(X:existsb(fun temp=>bool_decide(name=temp))YaLw=true)by(apply List.existsb_exists;exists name;split;[exact Bad|apply bool_decide_spec;reflexivity]);congruence.
- intro Eq;apply Bool.negb_true_iff in D;apply(proj2(bool_decide_spec _))in Eq;congruence.
Qed.
Lemma name_in ks i:(i<List.length ks)%nat -> List.In(YG3 ks i)ks.
Proof. intros H;apply List.nth_In,H. Qed.
Definition Ybq7 {F} (s:state 64 F)a b carry:=
ready s /\ Yqi s "L" 0 /\ Yqi s "H" 0 /\ Yqi s "c" carry /\ carry<32*base32 /\
Yags s input_a a 8 /\ Yags s input_b b 8.
Lemma YfUa {F} (s u:state 64 F)a b k digit carry old :
(k<15)%nat -> Ybq7 s a b old -> YbEn s u k digit carry -> carry<32*base32 ->
Ybq7 u a b carry.
Proof.
intros K(_ & _ & _ & _ & _ & A & B)Exit Small;pose proof Exit as(R & L & H & C & D & Frame).
split;[exact R|];split;[exact L|];split;[exact H|];split;[exact C|];split;[exact Small|].
split;intros i I;[destruct(A i I)as[V S]|destruct(B i I)as[V S]];split;try assumption.
all:eapply(YeDh s u k digit carry);[exact K| |exact Exit|exact V].
- unfold YbiH;apply List.in_or_app;left;apply name_in;exact I.
- unfold YbiH;apply List.in_or_app;right;apply List.in_or_app;left;apply name_in;exact I.
Qed.
Lemma Ygs1 {A} (xs:list A)i k d:(i<k)%nat -> List.nth i(List.firstn k xs)d=List.nth i xs d.
Proof. revert xs i;induction k;intros xs i H;[lia|];destruct xs,i;try reflexivity;cbn;apply IHk;lia. Qed.
Lemma YfWX k i : (i<k /\ i<8)%nat -> List.In(YG3 factors i) (YbiH k).
Proof.
intros[Lt I];unfold YbiH;apply List.in_or_app;right;apply List.in_or_app;right.
unfold YeQj;replace(YG3 factors i)with(YG3(List.firstn k produced)i).
- apply name_in;rewrite List.length_firstn;change(List.length produced)with 15%nat;lia.
- unfold YG3;rewrite Ygs1 by lia;unfold produced;rewrite List.app_nth1 by exact I;reflexivity.
Qed.
Lemma YkLQ k i : (i<k /\ k<=15)%nat -> List.In(YG3 produced i) (YbiH k).
Proof.
intros[Lt K];unfold YbiH;apply List.in_or_app;right;apply List.in_or_app;right.
unfold YeQj;replace(YG3 produced i)with(YG3(List.firstn k produced)i).
- apply name_in;rewrite List.length_firstn;change(List.length produced)with 15%nat;lia.
- unfold YG3;rewrite Ygs1 by lia;reflexivity.
Qed.
Definition series k n:=List.flat_map YciP(List.seq k n).
Lemma YgZO {F} (s u t:state 64 F)k n:Ybyj s u(YciP k) -> Ybyj u t(series(S k)n) -> Ybyj s t(series k(S n)).
Proof. intros First Rest tail;cbn[series List.seq List.flat_map];rewrite List.fold_right_app,First;apply Rest. Qed.
Lemma YgjH {F} (s u:state 64 F)ks digits used k d c :
List.length digits=used -> Yags s ks digits used ->
(forall i,(i<used)%nat -> List.In(YG3 ks i) (YbiH k)) ->
YaKh k=YG3 ks used -> YbEn s u k d c -> d<base32 -> (k<15)%nat ->
Yags u ks(digits++[d]) (S used).
Proof.
intros Len Old Names Name Exit Small K i Bound;destruct(Nat.eq_dec i used)as[->|Ne].
- rewrite List.app_nth2 by lia;replace(used-List.length digits)%nat with O by lia;cbn[List.nth].
split;[rewrite <-Name;exact(proj1(proj2(proj2(proj2(proj2 Exit)))))|exact Small].
- assert(I:(i<used)%nat)by lia;rewrite List.app_nth1 by lia;destruct(Old i I)as[V Fits];split;[eapply(YeDh s u k d c _ _ K(Names i I)Exit V)|exact Fits].
Qed.
Theorem Ygmq {F} count(s:state 64 F)k a b prefix carry :
(k+count<=8)%nat -> List.length prefix=k -> Ybq7 s a b carry -> Yags s factors prefix k ->
let '(m,c):=lower_columns a b k count prefix carry in exists u,
Ybq7 u a b c /\ Yags u factors m(k+count) /\ Ybyj s u(series k count).
Proof.
revert s k prefix carry;induction count as[|count IH];intros s k prefix carry Limit Len Entry Digits.
- cbn[lower_columns];rewrite Nat.add_0_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as(R & L & H & C & Small & A & B).
assert(Min:Nat.min k 8=k)by lia;pose proof(Yf41 s k a b prefix carry ltac:(lia)A B ltac:(rewrite Min;exact Digits)R L H C Small)as Step.
unfold YbEo in Step;cbn[lower_columns];destruct(column_parts _)as[l h].
assert(K:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia);rewrite K in Step.
destruct Step as(u & Post & Next & Fits & Run).
pose proof(YfUa s u a b k _ _ carry ltac:(lia)Entry Post Next)as Eu.
pose proof(YgjH s u factors prefix k k _ _ Len Digits ltac:(intros;apply YfWX;lia)ltac:(unfold YaKh;rewrite K;reflexivity)Post Fits ltac:(lia))as Du.
pose proof(IH u(S k) (prefix++[YaTI(l+carry)]) (Ya2P l h carry)ltac:(lia)ltac:(rewrite List.length_app,Len;cbn;lia)Eu Du)as Tail.
destruct(lower_columns a b(S k)count _ _)as[m last];destruct Tail as(t & Et & Dt & Rt).
exists t;split;[exact Et|];split;[replace(k+S count)%nat with(S k+count)%nat by lia;exact Dt|eapply YgZO;eassumption].
Qed.
Lemma YjX9 k i : (8<=k<=15 /\ i<k-8)%nat ->
List.In(YG3 outputs i) (YbiH k).
Proof.
intros B;replace(YG3 outputs i)with(YG3 produced(8+i)).
- apply YkLQ;lia.
- unfold YG3,produced;rewrite List.app_nth2 by(change(8<=8+i)%nat;lia).
change(List.length factors)with 8%nat;replace(8+i-8)%nat with i by lia;reflexivity.
Qed.
Theorem Yhme {F} count(s:state 64 F)k a b m past carry :
(8<=k /\ k+count<=15)%nat -> List.length past=(k-8)%nat ->
Ybq7 s a b carry -> Yags s factors m 8 -> Yags s outputs past(k-8) ->
let '(ds,last):=upper_columns a b m k count carry in exists u,
Ybq7 u a b last /\ Yags u outputs(past++ds) (k+count-8) /\ Ybyj s u(series k count).
Proof.
revert s k past carry;induction count as[|count IH];intros s k past carry Limit Len Entry Factors Digits.
- cbn[upper_columns];rewrite Nat.add_0_r,List.app_nil_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as(R & L & H & C & Small & A & B).
assert(Min:Nat.min k 8=8%nat)by lia;pose proof(Yf41 s k a b m carry ltac:(lia)A B ltac:(rewrite Min;exact Factors)R L H C Small)as Step.
unfold YbEo in Step;cbn[upper_columns];destruct(column_parts _)as[l h].
assert(K:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia);rewrite K in Step.
destruct Step as(u & Post & Next & Fits & Run).
pose proof(YfUa s u a b k _ _ carry ltac:(lia)Entry Post Next)as Eu.
assert(Fu:Yags u factors m 8).
{ intros i I;destruct(Factors i I)as[V FitsM];split;[eapply(YeDh s u k _ _ _ _ ltac:(lia) (YfWX k i ltac:(lia))Post V)|exact FitsM]. }
pose proof(YgjH s u outputs past(k-8)k _ _ Len Digits ltac:(intros;apply YjX9;lia)ltac:(unfold YaKh;rewrite K;reflexivity)Post Fits ltac:(lia))as Du.
replace(S(k-8))with(S k-8)%nat in Du by lia.
pose proof(IH u(S k) (past++[YCe(l+carry)]) (Ya2O l h carry)ltac:(lia)ltac:(rewrite List.length_app,Len;cbn;lia)Eu Fu Du)as Tail.
destruct(upper_columns a b m(S k)count _)as[ds last];destruct Tail as(t & Et & Dt & Rt).
exists t;split;[exact Et|];split;[rewrite <-List.app_assoc in Dt;replace(k+S count-8)%nat with(S k+count-8)%nat by lia;exact Dt|eapply YgZO;eassumption].
Qed.
Definition YaT6 a b:=
let '(m,c):=lower_columns a b 0 8[]0 in upper_columns a b m 8 7 c.
End QaRz.

Module QaQh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Lemma Yh7U a b ds last :
List.length a=8%nat -> List.length b=8%nat -> YuF a<YgS -> YuF b<YgS ->
YaT6 a b=(ds,last) -> List.length ds=7%nat /\ last<base32 /\ YuF ds+base32^7*last<2*YgS.
Proof.
intros A B Va Vb;unfold YaT6;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YeH1 a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms & -> & Len & Small & T).
destruct(YfgY a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:YuF a*YuF b+YuF ms*YgS=YAi*(YuF ds+base32^7*last)).
{ apply YevF;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YfeF;[exact T|exact High]. }
pose proof(Yeoz _ Small)as M;rewrite Len in M;change(YuF ms<YAi)in M.
assert(P:2*YgS<YAi)by(vm_compute;reflexivity).
assert(Ubound:YuF ds+base32^7*last<2*YgS).
{ assert(YuF a*YuF b<YgS*YgS)by(apply N.mul_lt_mono;assumption).
assert(YuF ms*YgS<YAi*YgS)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert(YgS*YgS<=YAi*YgS)by(apply N.mul_le_mono_r;lia).
nia. }
split;[exact Out|split;[|exact Ubound]].
change YAi with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
Qed.
Definition Ycut l h:=Op Or[reg l;panLang.Shift ast.Lsl(reg h) (literal 32)]:exp 64.
Definition Ycuw l h:=l+h*base32.
Lemma YdK5 {F} (s:state 64 F)low high a b :
Yqi s low a -> Yqi s high b -> a<base32 -> b<base32 ->
eval s(Ycut low high)=Some(ValWord(n2w(Ycuw a b))).
Proof.
intros A B L H;cbn[Ycut eval reg literal extra.OPT_MMAP];unfold Yqi,Ya in A,B;rewrite A,B.
change(Some(ValWord(word_or(n2w a:word 64) (word_or(word_lsl(n2w b)32) (n2w 0))))=Some(ValWord(n2w(Ycuw a b)))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _))))),pack_words by(unfold base32 in *;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Definition Yc6a:=panLang.RStruct[Ycut "u0" "u1";Ycut "u2" "u3";Ycut "u4" "u5";Ycut "u6" "c"].
Lemma Yj0K a b : a<base32 -> b<base32 -> w2n(n2w(Ycuw a b):word 64)=Ycuw a b.
Proof. intros;apply Ycli;unfold Ycuw,base32 in *;lia. Qed.
Theorem Ygyt {F} (s:state 64 F)ds last : List.length ds=7%nat -> last<base32 ->
Yags s outputs ds 7 -> Yqi s "c" last ->
exists v,eval s Yc6a=Some v /\ number v(YuF ds+base32^7*last).
Proof.
intros Len Carry Live C.
do 7(let d:=fresh "d" in destruct ds as[|d ds];[discriminate Len|]);destruct ds;[|discriminate Len].
do 1(destruct(Live 0%nat ltac:(lia))as[R0 L0];destruct(Live 1%nat ltac:(lia))as[R1 L1];destruct(Live 2%nat ltac:(lia))as[R2 L2];
destruct(Live 3%nat ltac:(lia))as[R3 L3];destruct(Live 4%nat ltac:(lia))as[R4 L4];destruct(Live 5%nat ltac:(lia))as[R5 L5];destruct(Live 6%nat ltac:(lia))as[R6 L6]).
cbn[YG3 outputs List.nth]in R0,R1,R2,R3,R4,R5,R6,L0,L1,L2,L3,L4,L5,L6.
pose proof(YdK5 _ _ _ _ _ R0 R1 L0 L1)as E0;pose proof(YdK5 _ _ _ _ _ R2 R3 L2 L3)as E1;
pose proof(YdK5 _ _ _ _ _ R4 R5 L4 L5)as E2;pose proof(YdK5 _ _ _ _ _ R6 C L6 Carry)as E3.
unfold Yc6a;cbn[eval extra.OPT_MMAP];rewrite E0,E1,E2,E3;eexists;split;[reflexivity|].
unfold number;do 4 eexists;split;[reflexivity|];cbn[limbs_value YuF List.fold_right];rewrite !Yj0K by assumption.
unfold Ycuw;change base32 with 4294967296;change(4294967296^7)with 26959946667150639794667015087019630673637144422540572481103610249216;ring.
Qed.
End QaQh.

Module QaXx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaST QaER.
Import backend_common.
Definition Yceh a b:=if a<?b then YSn+a-b else a-b.
Lemma Yhr0 {F} : @pair_contract F(strlit "u256_sub") (fun a b ret=>number ret(Yceh a b)).
Proof.
eapply Yd4e with(p:=Yh guestFn_u256_sub)(sh:=YgM);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct(Yfgm s t a b c d e f g h ret A B E)as(rs & k & Chain & Out).
destruct(Yd0t _ _ _ E)as(i & j & l & z & R).
rewrite R in Out;assert(rs=[i;j;l;z])as -> by(apply YfgI;symmetry;exact Out).
exists i,j,l,z;split;[exact R|].
destruct(YegZ _ _ _ _ _ Chain ltac:(reflexivity))as(K & Sz & Sum).
change(limb_modulus[a;b;c;d])with YSn in Sum.
change(w2n(n2w 1:word 64))with 1 in Sum.
pose proof(Yaj6[i;j;l;z])as Bound;change(limb_modulus[i;j;l;z])with YSn in Bound.
unfold Yceh;destruct(N.ltb_spec(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));
destruct(N.eq_dec(w2n k)0)as[Zero|Non];[rewrite Zero,N.mul_0_r in Sum;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Sum;lia|rewrite Zero,N.mul_0_r in Sum;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Sum;lia].
Qed.
Lemma YlER {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 :
YhX s(strlit "a") [a0;a1;a2;a3] -> YhX s(strlit "b") [b0;b1;b2;b3] ->
exists(r0 r1 r2 r3 k:word 64),fst(evaluate(Yh guestFn_u256_add,s))=Some(panSem.Return(quad r0 r1 r2 r3)) /\
limbs_value[a0;a1;a2;a3]+limbs_value[b0;b1;b2;b3]=limbs_value[r0;r1;r2;r3]+YSn*w2n k.
Proof.
unfold YhX;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;split.
2:{ destruct(Ybnd a0 b0(n2w 0)r0 k0 ltac:(change(0<=1);lia)L0)as[C0 B0];
destruct(Ybnd _ _ _ _ _ C0 L1)as[C1 B1];
destruct(Ybnd _ _ _ _ _ C1 L2)as[C2 B2];
destruct(Ybnd _ _ _ _ _ C2 L3)as[C3 B3];
change(w2n(n2w 0:word 64))with 0 in B0;cbn[limbs_value];unfold radix in *;change YSn with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia. }
cbn[Yh guestFn_u256_add body];fold YaE5.
erewrite(YalV _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YkF|YkF|YkF|exact L0].
erewrite(YalV _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YkF|YkF|YkF|exact L1].
erewrite(YalV _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YkF|YkF|YkF|exact L2].
erewrite(YalV _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YkF|YkF|YkF|exact L3].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP Yayb set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YhrZ {F} : @pair_contract F(strlit "u256_add") (fun a b ret=>number ret((a+b)mod YSn)).
Proof.
eapply Yd4e with(p:=Yh guestFn_u256_add)(sh:=YgM);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct(YlER s _ _ _ _ _ _ _ _ A B)as(i & j & l & z & k & R & Sum);rewrite E in R;injection R as ->.
exists i,j,l,z;split;[reflexivity|rewrite Sum,(N.mul_comm YSn),N.Div0.mod_add,N.mod_small;[reflexivity|exact(Yaj6[i;j;l;z])]].
Qed.
End QaXx.

Module QaXy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Definition Ybse x m:=N.div2(if N.even x then x else x+m).
Lemma YhVO a b c d k:w2n k<=1 ->
limbs_value[YQy a b;YQy b c;YQy c d;YQy d k]=
N.div2(limbs_value[a;b;c;d]+YSn*w2n k).
Proof.
intro K;pose proof(Yb0a[a;b;c;d;k])as V.
assert(Z:w2n(word_lsr k 1)=0)by(rewrite w2n_lsr;apply N.div_small;change(w2n k<2);lia).
replace(limbs_value[a;b;c;d]+YSn*w2n k)with(limbs_value[a;b;c;d;k])by
(cbn[limbs_value];unfold YSn;change(2^256)with 115792089237316195423570985008687907853269984665640564039457584007913129639936;ring).
rewrite <-V;cbn[half_limbs limbs_value];rewrite Z;ring.
Qed.
Lemma YiZr {F} (s t:state 64 F)a b c d e f g h v :
code s=Yi -> YhX s(strlit "x") [a;b;c;d] -> YhX s(strlit "m") [e;f;g;h] ->
evaluate(Ycom,s)=(Some(panSem.Return v),t) ->
number v(N.div2(limbs_value[a;b;c;d]+limbs_value[e;f;g;h])).
Proof.
intros C X M E;unfold Ycom in E;cbn[Yh guestFn_mod_half body]in E.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args & p & ls & sh & ret & u & last & Args & L & Run & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;change(FLOOKUP(locals s)(strlit "x")=Some(quad a b c d))in X;change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in M;rewrite X,M in Args;injection Args as <-;change(lookup_code(code s) (strlit "u256_add_carry") [quad a b c d;quad e f g h]=Some(p,(ls,sh)))in L.
rewrite C,(YcrU(strlit "u256_add_carry") (strlit "a") (strlit "b") (Yh guestFn_u256_add_carry)YbrL a b c d e f g h ltac:(discriminate)Yd8G)in L;injection L as <- <- <-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(A:YhX entry(strlit "a") [a;b;c;d])by(unfold entry,YhX,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:YhX entry(strlit "b") [e;f;g;h])by(unfold entry,YhX,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yfnt entry _ _ _ _ _ _ _ _ A B)as(r0 & r1 & r2 & r3 & k & Out & Small & Sum);change(evaluate(Yh guestFn_u256_add_carry,entry)=(Some(panSem.Return ret),u))in Run;rewrite Run in Out;injection Out as ->.
set(st:=set_var(strlit "s") (packed[r0;r1;r2;r3;k]) (set_locals(locals s)u))in *.
assert(S:YhX st(strlit "s") [r0;r1;r2;r3;k])by(unfold st,YhX;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(evaluate(panLang.Return(YcQI(strlit "s")),st)=(Some(panSem.Return v),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite(YfZf _ _ _ _ _ _ _ S)in Tail;injection Tail as <- _.
unfold number;do 4 eexists;split;[reflexivity|rewrite Sum;apply YhVO,Small].
Qed.
Theorem YjIZ {F} (s t:state 64 F)a b c d e f g h v :
code s=Yi -> YhX s(strlit "x") [a;b;c;d] -> YhX s(strlit "m") [e;f;g;h] ->
evaluate(Yh guestFn_mod_half,s)=(Some(panSem.Return v),t) ->
number v(Ybse(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])).
Proof.
intros C X M E;change(Yh guestFn_mod_half)with(Seq(If(Yaf7(strlit "x")) (panLang.Return(YcBo(strlit "x")))panLang.Skip)Ycom)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite(YeHO _ _ _ _ _ _ X)in E.
unfold Ybse;destruct(N.even _)eqn:Even.
- change(negb(bool_decide(YOY true=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;rewrite(YcBp _ _ _ _ _ _ X)in E;injection E as <- _.
unfold number;do 4 eexists;split;[reflexivity|exact(Yb0a[a;b;c;d])].
- change(negb(bool_decide(YOY false=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;exact(YiZr s t _ _ _ _ _ _ _ _ v C X M E).
Qed.
End QaXy.

Module QaVN.
Import Base.
Import Qas5 QaMc QaMC QaOu.
Open Scope N_scope.
Fixpoint split_digits(count:nat)n :=
match count with O=>[] | S k=>YCe n::split_digits k(YXK n)end.
Lemma YdYt k n : List.length(split_digits k n)=k.
Proof. revert n;induction k;intros;cbn;auto. Qed.
Lemma split_value k n : n<base32^N.of_nat k -> YuF(split_digits k n)=n.
Proof.
revert n;induction k as[|k IH];intros n Fits.
- change(n<1)in Fits;change(0=n);lia.
- rewrite Nat2N.inj_succ,N.pow_succ_r' in Fits.
change(YCe n+base32*YuF(split_digits k(YXK n))=n).
rewrite IH;[symmetry;apply Ycbn|apply N.div_lt_upper_bound;[discriminate|exact Fits]].
Qed.
Definition bn_mul a b:=YaCw(split_digits 8 a) (split_digits 8 b).
Definition equivalent a b:=a mod YgS=b mod YgS.
Lemma YbbQ a b:a<YgS -> b<YgS ->
bn_mul a b<YgS /\ equivalent(YAi*bn_mul a b) (a*b).
Proof.
intros A B;assert(P:YgS<base32^8)by(vm_compute;reflexivity).
pose proof(YjJs(split_digits 8 a) (split_digits 8 b) (YdYt 8 a) (YdYt 8 b))as H.
rewrite(split_value 8 a ltac:(change(a<base32^8);lia)),(split_value 8 b ltac:(change(b<base32^8);lia))in H;exact(H A B).
Qed.
Lemma Ya3Y a b k : equivalent a b -> equivalent(a*k) (b*k).
Proof. unfold equivalent;intro H;rewrite(N.Div0.mul_mod a k YgS),(N.Div0.mul_mod b k YgS),H;reflexivity. Qed.
Definition YHa:N:=20988524275117001072002809824448087578619730785600314334253784976379291040311.
Definition YZC:N:=14921786541159648185948152738563080959093619838510245177710943249661917737183.




Local Opaque bn_mul.
Lemma Ydkg a b:a<YgS -> b<YgS -> equivalent(bn_mul a b) (a*b*YHa).
Proof.
intros A B;destruct(YbbQ a b A B)as[_ H].
pose proof(Ya3Y _ _ YHa H)as Scaled.
rewrite <-N.mul_assoc,(N.mul_comm(bn_mul a b)YHa),N.mul_assoc in Scaled.
unfold equivalent in *;rewrite <-Scaled,N.Div0.mul_mod.
change((YAi*YHa)mod YgS)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
 
Theorem Yjq4 top lead inv :
top<YgS -> lead<YgS -> inv<YgS -> equivalent(inv*lead)1 ->
bn_mul(bn_mul top(bn_mul inv YZC))lead=top.
Proof.
intros T L I Unit.
assert(S:YZC<YgS)by(vm_compute;reflexivity).
pose proof(proj1(YbbQ _ _ I S))as IS.
pose proof(proj1(YbbQ _ _ T IS))as QS.
pose proof(proj1(YbbQ _ _ QS L))as Reduced.
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv YZC))lead)top).
{ eapply eq_trans;[exact(Ydkg _ _ QS L)|].
pose proof(Ya3Y _ _(lead*YHa) (Ydkg _ _ T IS))as Q.
replace(bn_mul top(bn_mul inv YZC)*lead*YHa)with(bn_mul top(bn_mul inv YZC)*(lead*YHa))by ring.
eapply eq_trans;[exact Q|].
pose proof(Ya3Y _ _(top*YHa*lead*YHa) (Ydkg _ _ I S))as C.
replace(top*bn_mul inv YZC*YHa*(lead*YHa))with
(bn_mul inv YZC*(top*YHa*lead*YHa))by ring.
eapply eq_trans;[exact C|].
replace(inv*YZC*YHa*(top*YHa*lead*YHa))with
((inv*lead)*(YZC*YHa^3*top))by(change(YHa^3)with(YHa*YHa*YHa);ring).
eapply eq_trans;[exact(Ya3Y _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(Ya3Y(YZC*YHa^3)1 top ltac:(vm_compute;reflexivity))as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite !N.mod_small in Eq by assumption;exact Eq.
Qed.
End QaVN.

Module QaYq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Definition Y0t x y m:=if x<?y then x+m-y else x-y.
Lemma YfHy x y m : x<y -> y<m -> x<m -> m<YSn ->
(Yceh x y+m)mod YSn=x+m-y.
Proof.
intros XY YM XM M;unfold Yceh;rewrite(proj2(N.ltb_lt _ _)XY).
replace(YSn+x-y+m)with((x+m-y)+1*YSn)by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.
Definition YejP:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");Var Local(strlit "m")]:prog 64.
Lemma YiaK {F} (s t:state 64 F)d m v:code s=Yi -> Yn4 s(strlit "d")d ->
Yn4 s(strlit "m")m -> evaluate(Seq YejP(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->
number v((d+m)mod YSn).
Proof.
intros C D M E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YejP,s))as[[res|]u]eqn:Step.
- injection E as -> _;exfalso;exact(Yeba _ _ _ _ _ _ Step).
- destruct(Yauf _ _ _ _ _ Step)as(args & p & ls & sh & w & z & A & L & Run & Slots).
pose proof(@YhrZ F s _ _ d m args p ls sh w z C D M A L Run)as Out.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Slots,FLOOKUP_UPDATE in E.
change((if size_of_sh_with_ctxt(structs u)(shape_of w)<=?32 then(Some(panSem.Return w),empty_locals u)else(Some Error,u))=(Some(panSem.Return v),t))in E.
destruct(size_of_sh_with_ctxt(structs u)(shape_of w)<=?32);[injection E as -> _;exact Out|discriminate E].
Qed.
Theorem YjI1 {F} (s t:state 64 F)x y m v :
code s=Yi -> Yn4 s(strlit "x")x -> Yn4 s(strlit "y")y -> Yn4 s(strlit "m")m ->
x<m -> y<m -> m<YSn ->
evaluate(Yh guestFn_mod_sub,s)=(Some(panSem.Return v),t) -> number v(Y0t x y m).
Proof.
intros C X Y M Xb Yb Mb E;cbn[Yh guestFn_mod_sub body]in E.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args & p & ls & sh & cmp & u & last & Args & L & Run & Tail & End).
pose proof(@Yci6 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
set(mid:=set_var(strlit "lt") (ValWord(YOY(x<?y))) (set_locals(locals s)u))in *.
assert(Xm:Yn4 mid(strlit "x")x /\ Yn4 mid(strlit "y")y /\ Yn4 mid(strlit "m")m).
{ unfold mid,Yn4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm & Ym & Mm).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs & sub & l & shape & d & z & fin & V & Look & R & Rest & End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@Yhr0 F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in *.
assert(Cst:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:Yn4 st(strlit "d") (Yceh x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
assert(Mst:Yn4 st(strlit "m")m)by(unfold st,Yn4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mm).
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(if x<?y then n2w 1 else n2w 0))).
{ unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(x<?y);reflexivity. }
change(evaluate(Seq(If guard YejP panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
unfold Y0t;destruct(N.ltb_spec x y)as[Lt|Ge].
- rewrite <-(YfHy x y m Lt Yb Xb Mb);apply(YiaK st fin _ _ v Cst Dst Mst).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Rest.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Rest;cbn iota in Rest;rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
change(evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return v),fin))in Rest.
destruct Dst as(w & W & Nw);rewrite evaluate_eqn in Rest;cbn[evaluate_body eval]in Rest;rewrite W in Rest.
destruct(size_of_sh_with_ctxt(structs st)(shape_of w)<=?32);[injection Rest as -> _|discriminate Rest].
unfold Yceh in Nw;rewrite(proj2(N.ltb_ge _ _)Ge)in Nw;exact Nw.
Qed.
End QaYq.

Module QaWy.
Import Base.
Import Qas5 QaVN QaXy QaYq.
Open Scope N_scope.
Definition represents a u x:=x<YgS /\ equivalent(a*x)u.
Lemma YfUA a b k : equivalent a b -> equivalent(a+k) (b+k).
Proof. unfold equivalent;intro H;rewrite(N.Div0.add_mod a k),(N.Div0.add_mod b k),H;reflexivity. Qed.
Lemma YiCX a b k:equivalent(a+k) (b+k) -> equivalent a b.
Proof.
intro H;pose proof(YfUA _ _(YgS-k mod YgS)H)as E;unfold equivalent in *.
rewrite <-!N.add_assoc in E.
assert(K:(k+(YgS-k mod YgS))mod YgS=0).
{ rewrite <-(N.Div0.add_mod_idemp_l k(YgS-k mod YgS)YgS),(N.add_comm(k mod YgS)),N.sub_add by(apply N.lt_le_incl,N.mod_lt;vm_compute;discriminate);apply N.Div0.mod_same. }
rewrite(N.Div0.add_mod a),(N.Div0.add_mod b),K,!N.add_0_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma YiCW x y : equivalent(x*2) (y*2) -> equivalent x y.
Proof.
intro H;pose proof(Ya3Y _ _((YgS+1)/2)H)as E.
rewrite <-!N.mul_assoc in E;change(2*((YgS+1)/2))with(1+1*YgS)in E.
unfold equivalent in *;rewrite(N.Div0.mul_mod x),(N.Div0.mul_mod y),N.Div0.mod_add in E;
change(1 mod YgS)with 1 in E;rewrite !N.mul_1_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma YiZm x : let z:=Ybse x YgS in
z*2=if N.even x then x else x+YgS.
Proof.
unfold Ybse;destruct(N.even x)eqn:Ex.
- apply N.even_spec in Ex as[j ->];rewrite N.div2_double;lia.
- assert(Even:N.even(x+YgS)=true)by(rewrite N.even_add,Ex;reflexivity).
apply N.even_spec in Even as[j Eq];rewrite Eq,N.div2_double;lia.
Qed.
Lemma YkIf a u x : N.even u=true -> represents a u x ->
represents a(N.div2 u) (Ybse x YgS).
Proof.
intros Even[Bound Rep];pose proof(YiZm x)as Balance.
assert(Pos:0<YgS)by(vm_compute;reflexivity).
change(Ybse x YgS*2=if N.even x then x else x+YgS)in Balance;split;[destruct(N.even x);lia|].
apply YiCW;rewrite <-N.mul_assoc,Balance;apply N.even_spec in Even as[k Eq].
assert(U:N.div2 u*2=u)by(rewrite Eq,N.div2_double;lia);rewrite U.
destruct(N.even x);[exact Rep|];rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rep.
Qed.
Lemma YkIe a u v x y : v<=u -> represents a u x -> represents a v y ->
represents a(u-v) (Y0t x y YgS).
Proof.
intros Le[X Rx] [Y Ry];split.
- unfold Y0t;destruct(N.ltb_spec x y);lia.
- apply(YiCX _ _ v).
replace(u-v+v)with u by lia.
assert(E:equivalent(a*Y0t x y YgS+v) (a*Y0t x y YgS+a*y)).
{ rewrite(N.add_comm _ v),(N.add_comm _(a*y));apply YfUA;symmetry;exact Ry. }
eapply eq_trans;[exact E|];rewrite <-N.mul_add_distr_l.
unfold Y0t;destruct(N.ltb_spec x y).
+ replace(x+YgS-y+y)with(x+YgS)by lia;rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rx.
+ replace(x-y+y)with x by lia;exact Rx.
Qed.
Lemma Yjbi a:represents a a 1 /\ represents a YgS 0.
Proof.
unfold represents,equivalent;rewrite N.mul_1_r,N.mul_0_r,N.Div0.mod_same;repeat split;vm_compute;reflexivity.
Qed.
End QaWy.

Module Qio.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy QaI5.
Import QaK2 Qay Qb3 Qdx QOO QaER.
Local Opaque evaluate Yi.
Lemma Ypm {F} (s t:state 64 F)p q : evaluate(Seq p q,s)=(None,t) ->
exists mid,evaluate(p,s)=(None,mid) /\ evaluate(q,mid)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;
destruct(evaluate(p,s))as[[r|]mid];[discriminate|intro E;exists mid;auto].
Qed.
Lemma Ygtd {F} key aux(s t:state 64 F)a :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" -> code s=Yi ->
Yn4 s key a -> YKF s aux -> YKF s(strlit "m") ->
evaluate(YacX key aux,s)=(None,t) ->
exists n,Yn4 t key n /\ N.odd n=true /\ YarE n<=YarE a /\
YKF t aux /\ other_locals key aux s t.
Proof.
intros K D M Code(val & A & i & j & k & l & -> & <-)X Mod E.
destruct(Yf5c key aux s t i j k l K D M Code A X Mod E)
as(z0 & z1 & z2 & z3 & Z & Step & Xt & Keep).
destruct(Yf5m _ _ Step)as[P[Odd Bound]].
exists(limbs_value[z0;z1;z2;z3]);split;[|auto].
exists(quad z0 z1 z2 z3);split;[exact Z|];exists z0,z1,z2,z3;auto.
Qed.
Theorem Yjiz {F} (s t:state 64 F)a b :
code s=Yi -> YaOS s a b -> evaluate(YaWl,s)=(None,t) ->
exists i j,YaOS t i j /\ Y5J i j<Y5J a b.
Proof.
intros Code(U & V & X & Y & M)E;rewrite YdBw in E.
destruct(Ypm _ _ _ _ E)as(st & Fst & E1);rewrite(Ybfk YcQD eq_refl s st Fst)in E1.
destruct(Ypm _ _ _ _ E1)as(st2 & Snd & E2);rewrite(Ybfk Yc8s eq_refl s st2 Snd)in E2.
destruct(Ypm _ _ _ _ E2)as(mid & Uloop & E3).
destruct(Ypm _ _ _ _ E3)as(last & Vloop & Tail).
destruct(Ygtd u_key x1_key s mid a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
Code U X M Uloop)as(i & Ui & Oi & Li & Xm & Keep).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:Yn4 mid v_key b)by(eapply Yay4;[apply Keep;discriminate|exact V]).
assert(Ym:YKF mid x2_key)by(eapply YbRS;[apply Keep;discriminate|exact Y]).
assert(Mm:YKF mid(strlit "m"))by(eapply YbRS;[apply Keep;discriminate|exact M]).
destruct(Ygtd v_key x2_key mid last b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
Cm Vm Ym Mm Vloop)as(j & Vj & Oj & Lj & Yt & Keep2).
assert(I:YaOS last i j).
{ repeat split;try assumption;first[eapply Yay4;[apply Keep2;discriminate|eassumption]|
eapply YbRS;[apply Keep2;discriminate|eassumption]]. }
destruct(YlGA last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)
as(n & m & Out & Less);exists n,m;split;[exact Out|unfold Y5J in *;lia].
Qed.

Definition Ybte :=While(panLang.Const(n2w 1))YaWl.
Definition YeNL {F} (s:state 64 F)n :=mapped s /\ exists a b,YaOS s a b /\ n=1+Y5J a b.
Lemma YdIf {F} (s:state 64 F)key n : Yn4 s key n -> YKF s key.
Proof. intros(v & H & a & b & c & d & -> & N);exists a,b,c,d;exact H. Qed.
Lemma Ygtc {F} (s:state 64 F)key n : Yn4 s key n -> n<2^256.
Proof. intros(v & H & a & b & c & d & -> & <-);exact(Yaj6[a;b;c;d]). Qed.
Import Qib.
Lemma Ye6p {F} a b :
(forall s t:state 64 F,evaluate(a,s)<>(Some panSem.Continue,t)) ->
(forall s t:state 64 F,evaluate(b,s)<>(Some panSem.Continue,t)) ->
forall s t:state 64 F,evaluate(Seq a b,s)<>(Some panSem.Continue,t).
Proof.
intros A B s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]mid]eqn:R;[injection E as -> ->;exact(A _ _ R)|exact(B _ _ E)].
Qed.
Lemma Yf4T {F} p : guard_returns p=true -> forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]|vs|nm vs]|];try discriminate E;
destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Lemma YgcT {F} : forall s t:state 64 F,evaluate(YaWl,s)<>(Some panSem.Continue,t).
Proof.
rewrite YdBw;repeat apply Ye6p;
first[apply Yf4T;reflexivity|apply YaSI|apply YFQ;reflexivity].
Qed.
Lemma YjiJ {F} price : YcUL=Some price -> forall(s:state 64 F)n,
YeNL s n -> YbV s Ybte(YI Ybte+(YI Ybte+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(YnI YI _ _(@YeNL F)price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u(M & a & b & Inv & ->)G NZ Clock Run ok.
split.
- destruct Inv as(U & V & X & Y & Mod).
intro j;exact(@YjjF F price Q(dec_clock st)M(YdIf _ _ _ U) (YdIf _ _ _ V)X Y Mod z u _ Run ok).
- destruct z as[z|].
+ destruct z;try lia;exfalso;exact(YgcT _ _ Run).
+ destruct(Yjiz(dec_clock st)u _ _(proj1 M)Inv Run)as(i & j & Next & Less).
exists(1+Y5J i j);split;[lia|];split;[exact(YP _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition YdBy :=option_map(fun p=>let g:=YI Ybte in g+(g+p)*1023)YcUL.
Theorem YjiI {F} n : YdBy=Some n -> forall(s:state 64 F)a b,
mapped s -> YaOS s a b -> YbV s Ybte n.
Proof.
intros Q s a b M I r t k E nt W;unfold YdBy in Q.
destruct YcUL as[p|]eqn:P;[|discriminate Q];injection Q as <-.
assert(Inv:YeNL s(1+Y5J a b))by(split;[exact M|exists a,b;auto]).
pose proof(@YjiJ F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YgcX 256 a b ltac:(lia) (Ygtc _ _ _ U) (Ygtc _ _ _ V))as Cap.
set(g:=YI Ybte)in *;change(Y5J a b<=1022)in Cap.
change(k<=g+(g+p)*1023);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qio.

Module QaZy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Definition Yby7 {F} (s:state 64 F)a key aux :=
exists u x,Yn4 s key u /\ Yn4 s aux x /\ represents a u x.
Lemma YdG5 {F} (s t:state 64 F)a key aux :
FLOOKUP(locals t)key=FLOOKUP(locals s)key -> FLOOKUP(locals t)aux=FLOOKUP(locals s)aux ->
Yby7 s a key aux -> Yby7 t a key aux.
Proof. intros K A(u & x & U & X & P);exists u,x;split;[apply(Yay4 s);assumption|split;[apply(Yay4 s);assumption|exact P]]. Qed.
Lemma YhEm {F} (s t:state 64 F)aux x m :
code s=Yi -> Yn4 s aux x -> Yn4 s(strlit "m")m ->
evaluate(Ye6A aux,s)=(None,t) -> Yn4 t aux(Ybse x m).
Proof.
intros C(v & V & a & b & c & d & -> & <-) (w & W & e & f & g & h & -> & <-)E.
destruct(Yauf _ _ _ _ _ E)as(args & p & ls & sh & ret & u & A & L & Run & Slots).
cbn[extra.OPT_MMAP eval]in A;rewrite V,W in A;injection A as <-.
rewrite C,(YcrU(strlit "mod_half") (strlit "x") (strlit "m") (Yh guestFn_mod_half)YgM a b c d e f g h ltac:(discriminate)Yf5a)in L;injection L as <- <- <-.
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
apply(YjIZ entry u _ _ _ _ _ _ _ _ ret C);[| |exact Run].
all:unfold entry,YhX,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YiZn {F} (s t:state 64 F)key aux a b c d x m :
key<>aux -> key<>strlit "m" -> code s=Yi -> YhX s key[a;b;c;d] ->
Yn4 s aux x -> Yn4 s(strlit "m")m ->
evaluate(YaBv key aux,s)=(None,t) -> Yn4 t aux(Ybse x m).
Proof.
intros D K C H X M E;unfold YaBv in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(YcBp _ _ _ _ _ _ H)in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
set(mid:=set_var key(packed(half_limbs[a;b;c;d]))s).
apply(YhEm mid t aux x m C);[| |exact E].
all:apply(Yay4 s);try assumption;unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem Yf5d {F} (s t:state 64 F)a key aux :
key<>aux -> key<>strlit "m" -> aux<>strlit "m" -> code s=Yi ->
Yn4 s(strlit "m")YgS -> Yby7 s a key aux -> evaluate(YacX key aux,s)=(None,t) ->
Yby7 t a key aux /\ Yn4 t(strlit "m")YgS /\ other_locals key aux s t.
Proof.
intros D K J;remember(clock s)as k eqn:Clock;revert s t Clock.
induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t Clock C M Side E.
destruct Side as(n & x & U & X & Rep);pose proof U as(v & V & i & j & l & o & -> & Eq).
assert(H:YhX s key[i;j;l;o])by exact V.
unfold YacX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YeHO _ _ _ _ _ _ H),Eq in E.
destruct(N.even n)eqn:Even;cbn[YOY ValWord bool_decide negb]in E.
2:{ injection E as <-;split;[exists n,x;auto|split;[exact M|red;reflexivity]]. }
destruct(clock s=?0)eqn:Valid;[discriminate E|apply N.eqb_neq in Valid];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaBv key aux,dec_clock s))as[r u]eqn:Step.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(Yf49(dec_clock s)u key aux r i j l o D K J C H(YdIf s _ _ X) (YdIf s _ _ M)Step nt)as[-> [Hu[Qu Keep]]].
assert(Mu:Yn4 u(strlit "m")YgS)by(apply(Yay4 s);[apply Keep;congruence|exact M]).
pose proof(YiZn(dec_clock s)u key aux i j l o x YgS D K C H X M Step)as Xu.
assert(Uu:Yn4 u key(N.div2 n)).
{ eexists;split;[exact Hu|];unfold number;do 4 eexists;split;[reflexivity|rewrite <-Eq;exact(Yb0a[i;j;l;o])]. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Mu
ltac:(exists(N.div2 n),(Ybse x YgS);split;[exact Uu|split;[exact Xu|apply YkIf;assumption]])E)
as(Post & Mod & Tail).
split;[exact Post|split;[exact Mod|intros name NK NA;rewrite Tail,Keep by assumption;reflexivity]].
Qed.
End QaZy.

Module Qa0M.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Lemma YhEk {F} (s t:state 64 F)aux other x y m :
code s=Yi -> Yn4 s aux x -> Yn4 s other y -> Yn4 s(strlit "m")m ->
x<m -> y<m -> m<YSn ->
evaluate(panLang.Call(Some(Some(Local,aux),None))(strlit "mod_sub") [Var Local aux;Var Local other;Var Local(strlit "m")],s)=(None,t) ->
Yn4 t aux(Y0t x y m).
Proof.
intros C(a & A & X) (b & B & Y) (c & M & Mod)Xb Yb Mb E.
destruct(Yauf _ _ _ _ _ E)as(args & p & ls & sh & ret & u & Vs & L & Run & Slots).
cbn[extra.OPT_MMAP eval]in Vs;rewrite A,B,M in Vs;injection Vs as <-.
assert(D:FLOOKUP Yi(strlit "mod_sub")=Some([(strlit "x",YgM);(strlit "y",YgM);(strlit "m",YgM)],(Yh guestFn_mod_sub,YgM)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
apply(YjI1 entry u x y m ret C);try assumption.
all:unfold Yn4,entry;cbn[locals set_locals];repeat rewrite FLOOKUP_UPDATE;
first[exists a;split;[reflexivity|exact X]|exists b;split;[reflexivity|exact Y]|exists c;split;[reflexivity|exact Mod]].
Qed.
Definition YaWk {F} (s:state 64 F)a:=
Yby7 s a u_key x1_key /\ Yby7 s a v_key x2_key /\ Yn4 s(strlit "m")YgS.
Lemma YkK8 {F} (s t:state 64 F)a :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
YaWk s a -> YaWk t a.
Proof.
intros Keep(U & V & M);split;[eapply(YdG5 s);[apply Keep;discriminate|apply Keep;discriminate|exact U]|].
split;[eapply(YdG5 s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|apply(Yay4 s);[apply Keep;discriminate|exact M]].
Qed.
Lemma Yg66 {F} (s t:state 64 F)a key other aux aux2 u v x y :
key<>aux -> key<>aux2 -> key<>strlit "m" -> code s=Yi ->
Yn4 s key u -> Yn4 s other v -> Yn4 s aux x -> Yn4 s aux2 y ->
Yn4 s(strlit "m")YgS -> represents a u x -> represents a v y -> v<=u ->
evaluate(YcEO key other aux aux2,s)=(None,t) ->
Yby7 t a key aux /\ other_locals key aux s t.
Proof.
intros D D2 DM C U V X Y M Rx Ry Le E.
destruct(YfgW s t key other aux aux2 u v D C U V Le E)as(New & Q & Keep).
unfold YcEO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[r|]st]eqn:B;[discriminate E|].
destruct(Yauf _ _ _ _ _ B)as(args & p & ls & sh & ret & z & A & L & Run & Slots).
assert(Move:forall k n,k<>key -> Yn4 s k n -> Yn4 st k n)by(intros k n Diff;apply Yay4;rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cs:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
pose proof(YhEk st t aux aux2 x y YgS Cs(Move aux x ltac:(congruence)X) (Move aux2 y ltac:(congruence)Y) (Move(strlit "m")YgS ltac:(congruence)M) (proj1 Rx) (proj1 Ry)ltac:(vm_compute;reflexivity)E)as Updated.
split;[exists(u-v),(Y0t x y YgS);split;[exact New|split;[exact Updated|apply YkIe;assumption]]|exact Keep].
Qed.
Theorem YlGH {F} (s t:state 64 F)a : code s=Yi -> YaWk s a ->
evaluate(YcEN,s)=(None,t) -> YaWk t a.
Proof.
intros C I E;rewrite YhlZ in E.
destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & z & last & Args & L & Run & Branch & End).
destruct I as[(u & x & U & X & Rx) [(v & y & V & Y & Ry)M]].
pose proof(@Yci6 F s u_key v_key u v args p ls sh ret z C U V Args L Run)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YOY(u<?v))) (set_locals(locals s)z))in *.
assert(Move:forall key n,key<>strlit "ult" -> Yn4 s key n -> Yn4 entry key n)by
(intros key n D;apply Yay4;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
apply(YkK8 last);[intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence|].
unfold Ye5G in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YOY(u<?v))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(u<?v)eqn:Ord;cbn[YOY ValWord word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(Yg66 entry last a v_key u_key x2_key x1_key v u y x ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ce
(Move v_key v ltac:(discriminate)V) (Move u_key u ltac:(discriminate)U) (Move x2_key y ltac:(discriminate)Y) (Move x1_key x ltac:(discriminate)X) (Move(strlit "m")YgS ltac:(discriminate)M)Ry Rx ltac:(lia)Branch)as[New Keep].
split;[exists u,x;split;[|split;[|exact Rx]]; (eapply(Yay4 entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
split;[exact New|eapply(Yay4 entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]]].
- apply N.ltb_ge in Ord.
destruct(Yg66 entry last a u_key v_key x1_key x2_key u v x y ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ce
(Move u_key u ltac:(discriminate)U) (Move v_key v ltac:(discriminate)V) (Move x1_key x ltac:(discriminate)X) (Move x2_key y ltac:(discriminate)Y) (Move(strlit "m")YgS ltac:(discriminate)M)Rx Ry Ord Branch)as[New Keep].
split;[exact New|];split;[exists v,y;split;[|split;[|exact Ry]]; (eapply(Yay4 entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
eapply(Yay4 entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]].
Qed.
End Qa0M.

Module QaMD.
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
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Definition YjKi := match Yh guestFn_calculate_message_call_gas with
| DecCall _ _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ tail))))=>tail
| _=>panLang.Skip end.
Definition YfZR := panLang.Return(panLang.RStruct
[Op Add[Var Local(strlit "g");Var Local(strlit "extra_gas")];
Op Add[Var Local(strlit "g");Var Local(strlit "stipend")]]):prog 64.
Lemma YfZS {F} (s t:state 64 F)g extra stipend out :
Ya s(strlit "g")g -> Ya s(strlit "extra_gas")extra ->
Ya s(strlit "stipend")stipend ->
evaluate(YfZR,s)=(Some(panSem.Return out),t) ->
out=panSem.RStruct[ValWord(g+extra)%w;ValWord(g+stipend)%w].
Proof.
intros G E S Run;apply Yuw in Run;cbn[eval extra.OPT_MMAP]in Run;rewrite !G,E,S in Run.
change(Some(panSem.RStruct[ValWord(g+(extra+n2w 0))%w;ValWord(g+(stipend+n2w 0))%w])=Some out)in Run.
rewrite !(proj1 WORD_ADD_0)in Run;congruence.
Qed.
Ltac msg_locals := unfold Ya in *;cbn[set_var set_locals locals];
repeat rewrite FLOOKUP_UPDATE;cbn;assumption || reflexivity.
Lemma Yh14 {F} (s t:state 64 F)g mx stipend out :
Ya s(strlit "g")g -> Ya s(strlit "mx")mx ->
Ya s(strlit "extra_gas") (n2w 0) -> Ya s(strlit "stipend")stipend ->
evaluate(Seq(If(Cmp Lower(Var Local(strlit "mx")) (Var Local(strlit "g")))
(Assign Local(strlit "g") (Var Local(strlit "mx")))panLang.Skip)YfZR,s)=(Some(panSem.Return out),t) ->
let f:=if w2n mx <? w2n g then mx else g in out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w].
Proof.
intros G M Z S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite M,G in Run.
cbn[ValWord word_cmp]in Run;rewrite word_lo_w2n in Run;destruct(w2n mx <? w2n g).
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite M in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
pose proof(YfZS(set_var(strlit "g") (ValWord mx)s)t mx(n2w 0)stipend out ltac:(msg_locals)ltac:(msg_locals)ltac:(msg_locals)Run)as H;rewrite(proj1 WORD_ADD_0)in H;exact H.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;pose proof(YfZS _ _ _ _ _ _ G Z S Run)as H;rewrite(proj1 WORD_ADD_0)in H;exact H.
Qed.

Theorem YjKj {F} (s t:state 64 F)left request stipend out :
Ya s(strlit "gas_left")left -> Ya s(strlit "gas")request ->
Ya s(strlit "stipend")stipend -> Ya s(strlit "extra_gas") (n2w 0) ->
Ya s(strlit "memory_cost") (n2w 0) ->
evaluate(YjKi,s)=(Some(panSem.Return out),t) ->
exists f,out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min(w2n request) (w2n left-w2n left/64).
Proof.
intros L R S X M E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(avail & u & A & Tail & _).
cbn[eval extra.OPT_MMAP]in A;rewrite L,M,X in A.
change(Some(ValWord((left-n2w 0)-n2w 0)%w)=Some avail)in A.
assert(sub0:forall w:word 64,(w-n2w 0)%w=w)by(intro w;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
rewrite !sub0 in A;injection A as <-.
set(st:=set_var(strlit "avail") (ValWord left)s)in *.
assert(Av:Ya st(strlit "avail")left)by(unfold st;msg_locals).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(mx & v & B & Next & _).
cbn[eval extra.OPT_MMAP]in B;rewrite !Av in B.
change(Some(ValWord(left-word_lsr left 6)%w)=Some mx)in B;injection B as <-.
set(limit:=(left-word_lsr left 6)%w)in *.
set(st':=set_var(strlit "mx") (ValWord limit)st)in *.
assert(Rq:Ya st' (strlit "gas")request)by(unfold st',st;msg_locals).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(g & z & Val & Run & _).
change(FLOOKUP(locals st') (strlit "gas")=Some g)in Val;rewrite Rq in Val;injection Val as <-.
set(entry:=set_var(strlit "g") (ValWord request)st')in *.
pose proof(Yh14 entry z request limit stipend out ltac:(unfold entry,st',st;msg_locals)
ltac:(unfold entry,st',st;msg_locals)ltac:(unfold entry,st',st;msg_locals)ltac:(unfold entry,st',st;msg_locals)Run)as Result.
assert(Bound:w2n limit=w2n left-w2n left/64).
{ unfold limit;rewrite word_sub_w2n;[rewrite w2n_lsr;reflexivity|].
apply WORD_LS;rewrite w2n_lsr;change(w2n left/64<=w2n left);apply N.div_le_upper_bound;lia. }
destruct(N.ltb_spec(w2n limit) (w2n request));[exists limit|exists request];split;try exact Result;lia.
Qed.
End QaMD.

Module QJw.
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
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import QaMD.
Lemma YlTS {F} (s t:state 64 F)out :
Ya s(strlit "a") (n2w 0) -> Ya s(strlit "b") (n2w 0) ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum & u & V & Run & _).
cbn[eval extra.OPT_MMAP]in V;rewrite A,B in V;change(Some(ValWord(n2w 0))=Some sum)in V;injection V as <-.
set(entry:=set_var(strlit "s") (ValWord(n2w 0))s)in *.
assert(S:Ya entry(strlit "s") (n2w 0))by(unfold entry;msg_locals).
assert(X:Ya entry(strlit "a") (n2w 0))by(unfold entry;msg_locals).
assert(G:eval entry(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite S,X;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
change(evaluate(panLang.Return(Var Local(strlit "s")),entry)=(Some(panSem.Return out),u))in Tail.
apply Yuw in Tail;change(FLOOKUP(locals entry) (strlit "s")=Some out)in Tail;rewrite S in Tail;congruence.
Qed.
Definition YjKk :=match Yh guestFn_calculate_message_call_gas with
| DecCall _ _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition forwarded(request left stipend:word 64)out :=
exists f:word 64,out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min(w2n request) (w2n left-w2n left/64).
Lemma YgqB {F} (s t:state 64 F)left request stipend out :
code s=Yi -> Ya s(strlit "gas_left")left -> Ya s(strlit "gas")request ->
Ya s(strlit "stipend")stipend -> Ya s(strlit "extra_gas") (n2w 0) ->
Ya s(strlit "memory_cost") (n2w 0) ->
evaluate(YjKk,s)=(Some(panSem.Return out),t) -> forwarded request left stipend out.
Proof.
intros C L R S X M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & mid & z & Args & D & Call & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,M in Args;injection Args as <-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct(_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>pose proof(YlTS entry mid val ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call)as -> end.
set(entry:=set_var(strlit "need") (ValWord(n2w 0)) (set_locals(locals s)mid))in *.
assert(Need:Ya entry(strlit "need") (n2w 0))by(unfold entry;msg_locals).
assert(Gl:Ya entry(strlit "gas_left")left)by(unfold entry;msg_locals).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite Gl,Need in Tail.
cbn[ValWord word_cmp]in Tail;rewrite word_lo_w2n in Tail;change(w2n(n2w 0:word 64))with 0 in Tail.
assert(Z:(w2n left <? 0)=false)by(apply N.ltb_ge;lia);rewrite Z in Tail;change(bool_decide(n2w 0=n2w 0:>word 64))with true in Tail.
rewrite(evaluate_eqn panLang.Skip)in Tail.
exact(YjKj entry z left request stipend out Gl ltac:(unfold entry;msg_locals)ltac:(unfold entry;msg_locals)ltac:(unfold entry;msg_locals)ltac:(unfold entry;msg_locals)Tail).
Qed.


Definition YIc := panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)] : v 64.
Lemma Yfk4 {F} (s t:state 64 F)out :
FLOOKUP(locals s) (strlit "a")=Some YIc ->
evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 1).
Proof.
intros V E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv[Yh guestFn_u256_is_zero body]in p in
lazymatch form with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite !V;reflexivity)end end.
pose proof(guard_return _ _ _ _ _ _ _ G E)as B;change(Some(ValWord(n2w 1))=Some out)in B;congruence.
Qed.
Lemma Ylkx {F} (s mid:state 64 F)args pc ls rt val :
code s=Yi -> FLOOKUP(locals s) (strlit "value")=Some YIc ->
extra.OPT_MMAP(eval s) [Var Local(strlit "value")]=Some args ->
lookup_code(code s) (strlit "u256_is_zero")args=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) -> val=ValWord(n2w 1).
Proof.
intros C V A D E;cbn[extra.OPT_MMAP eval]in A;rewrite V in A;injection A as <-.
assert(Found:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct(_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of E with evaluate(_,?entry)=_=>exact(Yfk4 entry mid val ltac:(vm_compute;reflexivity)E)end.
Qed.
Theorem Yfy0 {F} (s t:state 64 F)left request out :
code s=Yi -> Ya s(strlit "gas_left")left -> Ya s(strlit "gas")request ->
Ya s(strlit "extra_gas") (n2w 0) -> Ya s(strlit "memory_cost") (n2w 0) ->
evaluate(Yh guestFn_calculate_message_call_gas,s)=(Some(panSem.Return out),t) ->
exists stipend, (stipend=n2w 0 \/ stipend=n2w 2300) /\ (FLOOKUP(locals s) (strlit "value")=Some YIc -> stipend=n2w 0) /\ forwarded request left stipend out.
Proof.
intros C L R X M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & mid & z & Args & Found & Call & Tail & _).
pose proof(fun Z=>Ylkx s mid args pc ls rt val C Z Args Found Call)as Static.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(ini & u & [= <-] & Run & _).
set(vst:=set_var(strlit "vz")val(set_locals(locals s)mid))in *.
set(st:=set_var(strlit "stipend") (ValWord(n2w 0))vst)in *.
assert(V:FLOOKUP(locals st) (strlit "vz")=Some val)by(unfold st,vst;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite V in Run.
destruct val as[[w]| |];try discriminate Run.
cbn[ValWord word_cmp]in Run;destruct(bool_decide(w=n2w 0))eqn:Vz.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exists(n2w 2300);split;[right;reflexivity|];split.
{ intro Z;specialize(Static Z);injection Static as ->;discriminate Vz. }
refine(YgqB _ u left request(n2w 2300)out _ _ _ _ _ _ Run);
first[exact(eq_trans Cm C)|unfold st,vst;cbn[set_kvar];msg_locals].
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;exists(n2w 0);split;[left;reflexivity|];split;[reflexivity|].
refine(YgqB st u left request(n2w 0)out _ _ _ _ _ _ Run);
first[exact(eq_trans Cm C)|unfold st,vst;msg_locals].
Qed.
End QJw.

Module QmJ.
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
Import QaJ Qa7.
Import QdQ Qav.
Local Opaque evaluate.
Import QJw QaMD.
Lemma YbSQ(a b:word 64) : word_or a b=n2w 0 -> a=n2w 0 /\ b=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold word_or in E;rewrite w2n_n2w in E;change(w2n(n2w 0:word 64))with 0 in E.
assert(log_bound:forall w:word 64,N.log2(w2n w)<64).
{ intro w;pose proof(w2n_lt w)as B;change(w2n w<2^64)in B;destruct(N.eq_dec(w2n w)0)as[->|nz];[reflexivity|apply(proj1(N.log2_lt_pow2(w2n w)64 ltac:(lia)));exact B]. }
rewrite N.mod_small in E by(change(N.lor(w2n a) (w2n b)<2^64);
destruct(N.eq_dec(N.lor(w2n a) (w2n b))0)as[->|nz];[reflexivity|apply(proj2(N.log2_lt_pow2(N.lor(w2n a) (w2n b))64 ltac:(lia)));rewrite N.log2_lor;pose proof(log_bound a);pose proof(log_bound b);lia]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite <- (n2w_w2n a),A|rewrite <- (n2w_w2n b),B];reflexivity.
Qed.
Definition YiK(a b c d:word 64) := panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Lemma Yb4w {F} (s t:state 64 F)a b c d out :
FLOOKUP(locals s) (strlit "a")=Some(YiK a b c d) -> YiK a b c d<>YIc ->
evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros V nz E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv[Yh guestFn_u256_is_zero body]in p in
lazymatch form with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(n2w 0)))end end.
{ cbn[eval extra.OPT_MMAP];rewrite !V.
change(Some(ValWord(if bool_decide(word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
destruct(bool_decide _)eqn:Z;[|reflexivity];apply bool_decide_spec in Z.
apply YbSQ in Z as[-> Z];apply YbSQ in Z as[-> Z];apply YbSQ in Z as[-> Z];apply YbSQ in Z as[-> _];contradiction nz;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G E)as Tail;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return out),t))in Tail.
apply Yuw in Tail;injection Tail as <-;reflexivity.
Qed.
End QmJ.

Module Qa1B.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qas5 QaMc QU QaeZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QaRz QaQg QaOu QaMC QaOt QaBR Qaiy QarD QeT QazA.
Import QaQh QN QT QhI QaaY QaDe.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeT QaJ6 QaI5 QaOs QaI4 QazW.
Import QaXx Qaiy.
Import QaXy QaWy QaK2 Qio.
Import QaYq QaZy QaMB.
Import Qa0M QmJ QaVN.
Fixpoint local_control(allow_return:bool) (p:prog 64):bool:=
match p with panLang.Skip|Assign Local _ _|panLang.Call(Some(Some(Local,_),None))_ _=>true
|Seq l r|If _ l r=>local_control allow_return l && local_control allow_return r
|DecCall _ _ _ _ q|While _ q=>local_control allow_return q
|panLang.Return _=>allow_return|_=>false end.
Definition excluded(allow_return:bool) (r:result 64):Prop:=match r with panSem.Break=>True|panSem.Return _=>allow_return=false|_=>False end.
Lemma YlLN {F} allow g b out : excluded allow out ->
(forall s t:state 64 F,evaluate(b,s)<>(Some out,t)) ->
forall s t:state 64 F,evaluate(While g b,s)<>(Some out,t).
Proof.
intros X No s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Eq t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- _;contradiction].
destruct(negb _);[|discriminate E];destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
1:destruct r;try solve[discriminate E|injection E as <- <-;exact(No _ _ B)].
all:exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma YdEH {F} allow p out: local_control allow p=true -> excluded allow out ->
forall s t:state 64 F,evaluate(p,s)<>(Some out,t).
Proof.
induction p;intro Safe;try discriminate Safe;intro X;try solve[apply YlLN with(allow:=allow);[exact X|apply IHp;assumption]].
all:intros st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct v;try discriminate Safe;destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <- _;contradiction.
- apply Bool.andb_true_iff in Safe as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U;[injection E as -> ->;exact(IHp1 A X _ _ U)|exact(IHp2 B X _ _ E)].
- apply Bool.andb_true_iff in Safe as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;contradiction];destruct(negb _)in E;[exact(IHp1 A X _ _ E)|exact(IHp2 B X _ _ E)].
- destruct o as[[[[kind key]|][handler|]]|];try destruct kind;try discriminate Safe.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- _;contradiction].
destruct(clock st=?0);[injection E as <- _;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try solve[injection E as <- _;contradiction].
destruct(negb _)in E;[injection E as <- _;contradiction|];destruct(is_valid_value _ _ _ _);[discriminate E|injection E as <- _;contradiction].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- _;contradiction].
destruct(clock st=?0);[injection E as <- _;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u];[destruct r|];try solve[injection E as <- _;contradiction].
destruct(_ && _)%bool;[|injection E as <- _;contradiction];destruct(evaluate(p,_))as[r z]eqn:B;injection E as -> _;exact(IHp Safe X _ _ B).
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- _;cbn[excluded local_control]in X,Safe;congruence || contradiction.
Qed.
Definition Yb1K a ret:=exists x,number ret x /\ represents a 1 x.
Definition YiF6 key aux:=If(Cmp Equal(Op Or[YO3 key 1;YO3 key 2;YO3 key 3]) (panLang.Const(n2w 0)))
(If(Cmp Equal(YO3 key 0) (panLang.Const(n2w 1))) (panLang.Return(Var Local aux))panLang.Skip)panLang.Skip.
Lemma Yf4s {F} (s:state 64 F)a key aux :
Yby7 s a key aux -> checks s(YiF6 key aux) (fun u=>u=s) (Yb1K a).
Proof.
intros(n & x & (v & V & i & j & k & l & -> & <-) & (q & Q & X) & Rep).
apply YaMW;[|intros _;apply YaMY;reflexivity].
intros w G NZ;cbn[eval YO3 extra.OPT_MMAP]in G;rewrite V in G.
change(Some(ValWord(if bool_decide(word_or j(word_or k(word_or l(n2w 0)))=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide _)eqn:Z;[|injection G as <-;contradiction].
apply bool_decide_spec in Z;apply YbSQ in Z as[-> Z];apply YbSQ in Z as[-> Z];apply YbSQ in Z as[-> _].
apply YaMW;[|intros _;apply YaMY;reflexivity].
intros d D Nnz;cbn[eval YO3]in D;rewrite V in D.
change(Some(ValWord(if bool_decide(i=n2w 1)then n2w 1 else n2w 0))=Some(ValWord d))in D.
destruct(bool_decide _)eqn:I;[|injection D as <-;contradiction];apply bool_decide_spec in I;subst i.
apply YaMX;intros ret R;cbn[eval]in R;rewrite Q in R;injection R as <-;exists x;split;assumption.
Qed.
Lemma YeM {F} (s:state 64 F)p a : local_control false p=true ->
(forall t,evaluate(p,s)=(None,t) -> YaWk t a) ->
checks s p(fun t=>YaWk t a) (Yb1K a).
Proof.
intros Safe Next r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YdEH false p(panSem.Return _)Safe eq_refl _ _ E)|apply Next,E].
Qed.
Lemma YcLf {F} (s:state 64 F)p q pre fall ret :
checks s p pre ret -> (forall u,pre u -> checks u q fall ret) -> checks s(Seq p q)fall ret.
Proof. intros P Q;apply Yaqu;intros r t E;specialize(P _ _ E);destruct r as[res|];[exact P|apply Q,P]. Qed.
Theorem YjiE {F} (s:state 64 F)a : code s=Yi -> YaWk s a ->
checks s YaWl(fun t=>YaWk t a) (Yb1K a).
Proof.
intros C I;rewrite YdBw;destruct I as(U & V & M).
eapply YcLf;[exact(Yf4s s a u_key x1_key U)|];intros z ->.
eapply YcLf;[exact(Yf4s s a v_key x2_key V)|];intros z ->.
eapply YcLf with(pre:=fun t=>code t=Yi /\ YaWk t a).
- intros r t E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YdEH false(YacX u_key x1_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(Yf5d s t a u_key x1_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)C M U E)as(Nu & Mt & Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|split;[exact Nu|split;[eapply(YdG5 s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|exact Mt]]].
- intros t(Ct & Ut & Vt & Mt);eapply YcLf with(pre:=fun z=>code z=Yi /\ YaWk z a).
+ intros r z E;destruct r as[res|];[destruct res;try exact Logic.I;exfalso;eapply(YdEH false(YacX v_key x2_key) (panSem.Return _)eq_refl eq_refl _ _ E)|].
destruct(Yf5d t z a v_key x2_key ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ct Mt Vt E)as(Nv & Mz & Keep).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)Ct)|split;[eapply(YdG5 t);[apply Keep;discriminate|apply Keep;discriminate|exact Ut]|exact(conj Nv Mz)]].
+ intros z[Cz Iz];apply YeM;[reflexivity|intros last B;exact(YlGH z last a Cz Iz B)].
Qed.
Theorem YjiH {F} (s:state 64 F)a : code s=Yi -> YaWk s a ->
checks s Ybte(fun _=>False) (Yb1K a).
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s K C I r t E;change(Ybte)with(While(panLang.Const(n2w 1))YaWl)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact Logic.I|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaWl,dec_clock s))as[out u]eqn:B.
pose proof(YjiE(dec_clock s)a C I out u B)as Post.
destruct out as[res|];[destruct res|];try solve[injection E as <- <-;exact Post].
- exfalso;exact(YdEH true YaWl panSem.Break eq_refl Logic.I _ _ B).
- exfalso;exact(YgcT _ _ B).
- pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Post r t E).
Qed.
End Qa1B.
