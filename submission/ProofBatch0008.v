From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0007 ProofBatch0004 ProofBatch0001 ProofBatch0005 ProofBatch0002 ProofBatch0003.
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
Module Qa1z.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 QcT Qa1g Qa1a Qa1y.
Lemma YaOn {F} (s:state 64 F)key a b c d:Yir s key[a;b;c;d] ->eval s(YaLo key)=Some(ValWord(YQA(N.even(limbs_value[a;b;c;d])))).
Proof.
intro H;unfold Yir in H;cbn[YaLo YQF eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=Some(ValWord(YQA(N.even(limbs_value[a;b;c;d]))))).
change(limbs_value[a;b;c;d])with(w2n a+18446744073709551616*limbs_value[b;c;d]).
rewrite N.even_add,N.even_mul.
change(N.even 18446744073709551616)with true. rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition other_locals {F} key aux(s t:state 64 F) :=forall name,name<>key ->name<>aux ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Local Opaque evaluate Yh.
Lemma YaOo {F} (s t:state 64 F)key aux r a b c d:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yh ->Yir s key[a;b;c;d] ->YLU s aux ->YLU s(strlit "m") ->evaluate(YaLp key aux,s)=(r,t) ->r<>Some TimeOut ->r=None/\ Yir t key(half_limbs[a;b;c;d]) /\ YLU t aux/\ other_locals key aux s t.
Proof.
intros D K M C H A Mod E nt;unfold YaLp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(YaLq _ _ _ _ _ _ H)in E.
set(value:=packed(half_limbs[a;b;c;d])).
assert(V:is_valid_value s Local key value=true).
{ unfold is_valid_value;cbn[lookup_kvar];unfold Yir in H;rewrite H;apply bool_decide_spec;reflexivity. }
change(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d])))with value in E.
rewrite V in E;set(entry:=set_var key value s).
assert(keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name diff;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(keep_quad:forall name,name<>key ->YLU s name ->YLU entry name).
{ intros name diff(i&j&k&l&W);exists i,j,k,l;unfold Yir;rewrite keep by exact diff;exact W. }
destruct(YaMI entry aux r t C(keep_quad aux ltac:(congruence)A) (keep_quad(strlit "m")ltac:(congruence)Mod)E nt)as[-> [At Rest]];split;[reflexivity|];split.
- unfold Yir;rewrite Rest by exact D;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- split;[exact At|];intros name NK NA;rewrite Rest by exact NA;apply keep,NK.
Qed.
Inductive halves_to:N->N->Prop:=
|stop_odd x:N.even x=false ->halves_to x x|strip_even x y:N.even x=true ->halves_to(N.div2 x)y ->halves_to x y.
Lemma YaOp x y:halves_to x y ->0<x/\ N.odd y=true/\ YaLJ y<=YaLJ x.
Proof.
intro T;induction T as[x O|x y E next(P&O&R)].
- split;[destruct x;[discriminate|lia]|];split;[rewrite<-N.negb_even,O;reflexivity|lia].
- assert(0<x)as X by(destruct x;[inversion P|lia]).
pose proof(YaLK x X E);repeat split;assumption||lia.
Qed.
Theorem YaOq {F} key aux(s t:state 64 F)a b c d:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yh ->Yir s key[a;b;c;d] ->YLU s aux ->YLU s(strlit "m") ->evaluate(YaLw key aux,s)=(None,t) ->exists i j k l,Yir t key[i;j;k;l] /\ halves_to(limbs_value[a;b;c;d]) (limbs_value[i;j;k;l]) /\
YLU t aux/\ other_locals key aux s t.
Proof.
intros D K M;remember(clock s)as n eqn:Eq;revert s t a b c d Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d Eq Code H A Mod E.
unfold YaLw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaOn _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d]))eqn:G;cbn[YQA ValWord bool_decide negb]in E.
2:{ injection E as<-;exists a,b,c,d;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E.
destruct(evaluate(YaLp key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaOo(dec_clock s)u _ _ _ _ _ _ _ D K M Code H A Mod B nt)as[-> [W[Au Keep]]].
assert(Mu:YLU u(strlit "m")).
{ destruct Mod as(i&j&k&l&Mt);exists i,j,k,l;unfold Yir;rewrite Keep by congruence;exact Mt. }
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YSj a b) (YSj b c) (YSj c d) (word_lsr d 1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au Mu E)as(i&j&k&l&Ht&Step&At&Tail).
exists i,j,k,l;split;[exact Ht|];split.
- apply strip_even;[exact G|].
change(halves_to(limbs_value(half_limbs[a;b;c;d])) (limbs_value[i;j;k;l]))in Step.
rewrite YaLP in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End Qa1z.
Module Qa20.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN Qe3 QcT Qa1z Qa1g QbR QQ Qoe QcB QbM QbH Qat Qsz Qlb.
Definition YaOr:=outer_step guestFn_modinv_bin.
Fixpoint seq_tail(n:nat) (p:prog 64) :=match n,p with S i,Seq _ tail=>seq_tail i tail|_,_=>p end.
Definition seq_head(p:prog 64):=match p with Seq head _=>head|_=>p end.
Definition YaOs:=seq_head YaOr.
Definition YaOt:=seq_head(seq_tail 1 YaOr).
Definition YaOu:=seq_tail 4 YaOr.
Definition u_key:=strlit "u". Definition v_key:=strlit "v".
Definition x1_key:=strlit "x1". Definition x2_key:=strlit "x2".
Lemma YaOv:YaOr=Seq YaOs(Seq YaOt(Seq(YaLw u_key x1_key) (Seq(YaLw v_key x2_key)YaOu))).
Proof. reflexivity. Qed.
Fixpoint guard_returns(p:prog 64) :=match p with If _ a b=>guard_returns a&&guard_returns b|panLang.Return _|panLang.Skip=>true|_=>false end.
Local Opaque evaluate.
Lemma YaOw {F} p:guard_returns p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->t=s.
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- now injection E.
- apply Bool.andb_true_iff in H as[L R];destruct(eval st e)as[[[w]|vs|nm vs]|];try discriminate E.
destruct(negb _);[exact(IHp1 L _ _ E)|exact(IHp2 R _ _ E)].
- destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Definition YaOx:=[strlit "u256_lt";strlit "u256_sub";strlit "u256_add";strlit "mod_sub"].
Definition inverse_table:=List.fold_left Yul YaOx YaLz.
Lemma YaOy {F} : @Ydt F(YaW inverse_table).
Proof. apply(YoE Yul(fun t=>@Ydt F(YaW t)) (@YJn F)),YaM0. Qed.
Local Opaque inverse_table YaLz.
Definition YaOz:= (YdL(YaW inverse_table)YaOs,YdL(YaW inverse_table)YaOt,YaM1 u_key x1_key,YaM1 v_key x2_key,YdL(YaW inverse_table)YaOu).
Definition YaP0:=match YaOz with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e))))))))
|_=>None end.
Lemma YaP1 {F} key aux(s t:state 64 F)name:other_locals key aux s t ->name<>key ->name<>aux ->YLU s name ->YLU t name.
Proof. intros K D E(a&b&c&d&V);exists a,b,c,d;unfold Yir;rewrite K by assumption;exact V. Qed.
Theorem YaP2 {F} price:YaP0=Some price ->forall(s:state 64 F),mapped s ->YLU s u_key ->YLU s v_key ->YLU s x1_key ->YLU s x2_key ->YLU s(strlit "m") ->QcT.YbM s YaOr price.
Proof.
intros Q s M U V X Y Mod;unfold YaP0,YaOz in Q.
destruct(YdL _ YaOs)as[a|]eqn:A;[|discriminate Q].
destruct(YdL _ YaOt)as[b|]eqn:B;[|discriminate Q].
destruct(YaM1 u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(YaM1 v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(YdL _ YaOu)as[e|]eqn:E;[|discriminate Q].
injection Q as<-;rewrite YaOv;apply YsL.
- intros r t k;exact(@Ye8 F _ YaOy _ _ A s r t k M).
- intros t T;rewrite(YaOw YaOs eq_refl s t T);apply YsL.
+intros r u k;exact(@Ye8 F _ YaOy _ _ B s r u k M).
+intros u T2;rewrite(YaOw YaOt eq_refl s u T2);apply YsL.
*exact(@YaMN F u_key x1_key _ ltac:(discriminate)ltac:(discriminate)C s M U X Mod).
*intros mid Run;destruct U as(i&j&k&l&Us).
destruct(YaOq u_key x1_key s mid i j k l ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
(proj1 M)Us X Mod Run)as(i' &j' &k' &l' &Ui&Half&X' &Keep).
pose proof(YQ _ _ _ _ Run M)as Mmid.
apply YsL.
-- apply(@YaMN F v_key x2_key _ ltac:(discriminate)ltac:(discriminate)D mid Mmid).
all:eapply YaP1;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Ye8 F _ YaOy _ _ E last r t' k0(YQ _ _ _ _ R Mmid)).
Qed.
End Qa20.
Module Qa21.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a.
Definition number(v0:v 64)n:=exists a b c d,v0=quad a b c d/\ limbs_value[a;b;c;d]=n.
Definition YoG {F} (s:state 64 F)key n:=exists v,FLOOKUP(locals s)key=Some v/\ number v n.
Definition pair_contract {F} fn(pred:N->N->v 64->Prop) :=forall(s:state 64 F)k j a b args p ls sh ret t,code s=Yh ->YoG s k a ->YoG s j b ->extra.OPT_MMAP(eval s)[Var Local k;Var Local j]=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->pred a b ret.
Definition YaP3:=[(strlit "a",Yg7);(strlit "b",Yg7)].
Local Opaque Yh evaluate.
Lemma YaP4 {F} fn p sh(pred:N->N->v 64->Prop) :FLOOKUP Yh fn=Some(YaP3,(p,sh)) ->
(forall(entry t:state 64 F)a b c d e f g h ret,Yir entry(strlit "a") [a;b;c;d] ->Yir entry(strlit "b") [e;f;g;h] ->evaluate(p,entry)=(Some(panSem.Return ret),t) ->pred(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])ret) ->
@pair_contract F fn pred.
Proof.
intros D spec s k j n m args q ls shape ret t Code(v1&V1&a&b&c&d& -> & <-)
(v2&V2&e&f&g&h& -> & <-)A L E.
cbn[extra.OPT_MMAP eval]in A;rewrite V1,V2 in A;injection A as<-.
rewrite Code,(YaM6 fn(strlit "a") (strlit "b")p sh a b c d e f g h ltac:(discriminate)D)in L.
injection L as<- <- <-;eapply spec;[| |exact E];unfold Yir,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaP5 xs a b c d:packed xs=quad a b c d ->xs=[a;b;c;d].
Proof.
intro H;unfold packed,quad in H;injection H as H.
do 4(destruct xs as[|? xs];[discriminate H|]);destruct xs;injection H;congruence.
Qed.
Lemma YaP6 {F} : @pair_contract F(strlit "u256_lt") (fun a b v=>v=ValWord(YQA(a<?b))).
Proof.
eapply YaP4 with(p:=Yi guestFn_u256_lt)(sh:=One);[vm_compute;reflexivity|].
intros;match goal with A:Yir _ _ _,B:Yir _ _ _,E:evaluate _=_|- _=>rewrite(YaOl _ _ _ _ _ _ _ _ _ A B)in E;now injection E end.
Qed.
Lemma YaP7 {F} : @pair_contract F(strlit "u256_sub") (fun a b v=>b<=a ->number v(a-b)).
Proof.
eapply YaP4 with(p:=Yi guestFn_u256_sub)(sh:=Yg7);[vm_compute;reflexivity|].
intros entry t a b c d e f g h ret X Y E order.
destruct(YaLk entry t _ _ _ _ _ _ _ _ ret X Y E order)as(rs&Out&Val).
destruct(YaMR _ _ _ E)as(i&j&k&l& ->).
assert(rs=[i;j;k;l])as ->by(apply YaP5;symmetry;exact Out).
exists i,j,k,l;auto.
Qed.
Import Qa1z.
Definition YaP8 key other aux aux2:prog 64:=Seq(panLang.Call(Some(Some(Local,key),None)) (strlit "u256_sub") [Var Local key;Var Local other])
(panLang.Call(Some(Some(Local,aux),None)) (strlit "mod_sub") [Var Local aux;Var Local aux2;Var Local(strlit "m")]).
Lemma YaP9 {F} (s t:state 64 F)key other aux aux2 a b:key<>aux ->code s=Yh ->YoG s key a ->YoG s other b ->b<=a ->evaluate(YaP8 key other aux aux2,s)=(None,t) ->YoG t key(a-b) /\ YLU t aux/\ other_locals key aux s t.
Proof.
intros D C X Y order E;unfold YaP8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[z|]mid]eqn:Sub;[discriminate E|].
destruct(YaMW _ _ _ _ _ Sub)as(args&p&ls&sh&v&u&A&L&B&S).
pose proof(@YaP7 F s key other a b args p ls sh v u C X Y A L B order)as Diff.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)as Cm.
destruct(YaMW _ _ _ _ _ E)as(args2&p2&ls2&sh2&v2&u2&A2&L2&B2&S2).
split;[exists v;split;[rewrite S2,S,!FLOOKUP_UPDATE;destruct(decide _);try congruence;destruct(decide _);congruence|exact Diff]|].
split;[exact(YaMX mid t _ _ _ YaMZ Cm E)|].
intros name K J;rewrite S2,S,!FLOOKUP_UPDATE;destruct(decide _);[congruence|destruct(decide _);congruence].
Qed.
End Qa21.
Module Qa22.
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
Import QT QU QGJ Qyo Qio Qa21 QN QaO.
Local Opaque evaluate.
Open Scope N_scope.
Definition Y9H:=strlit "i".
Definition YaPA:=match Yi guestFn_fq_poly_deg with Dec _ _ _(Seq(While _(Seq _ rest))_)=>rest|_=>panLang.Skip end.
Definition YaPB:=Seq(Yw3 Y9H)YaPA.
Definition YaPC:=While(positive_guard Y9H)YaPB.
End Qa22.
Module Qa23.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z.
Definition YaPD {F} (s:state 64 F)a b:=YoG s u_key a/\ YoG s v_key b/\
YLU s x1_key/\ YLU s x2_key/\ YLU s(strlit "m").
Lemma YaPE {F} (s t:state 64 F)k n:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YoG s k n ->YoG t k n.
Proof. intros Eq(v&V&N);exists v;rewrite Eq;auto. Qed.
Lemma YaPF {F} (s t:state 64 F)k:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YLU s k ->YLU t k.
Proof. intros Eq(a&b&c&d&H);exists a,b,c,d;unfold Yir;rewrite Eq;exact H. Qed.
Lemma YaPG {F} (s t:state 64 F)a b:
(forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YaPD s a b ->YaPD t a b.
Proof.
intros Loc(U&V&X&Y&M);repeat split;first[eapply YaPE;[apply Loc;discriminate|eassumption]|eapply YaPF;[apply Loc;discriminate|eassumption]].
Qed.
Definition YaPH:prog 64:=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(YaP8 u_key v_key x1_key x2_key) (YaP8 v_key u_key x2_key x1_key).
Lemma YaPI:YaOu=DecCall(strlit "ult")One(strlit "u256_lt") [Var Local u_key;Var Local v_key]YaPH.
Proof. reflexivity. Qed.
Local Opaque Yh evaluate.
Theorem YaPJ {F} (s t:state 64 F)a b:code s=Yh ->YaPD s a b ->N.odd a=true ->N.odd b=true ->evaluate(YaOu,s)=(None,t) ->exists i j,YaPD t i j/\ Y7I i j<Y7I a b.
Proof.
intros Code I Oa Ob E;rewrite YaPI in E.
destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&w&u&last&A&L&C&Branch&End).
destruct I as(U&V&X&Y&M).
pose proof(@YaP6 F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YQA(a<?b))) (set_locals(locals s)u))in*.
assert(Mid:YaPD entry a b).
{ eapply(YaPG s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,YaPD last n m ->YaPD t n m).
{ intros n m;apply YaPG;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' &V' &X' &Y' &M').
unfold YaPH in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YQA(a<?b))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YQA ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YaP9 entry last v_key u_key x2_key x1_key b a ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+eapply YaPE;[apply Keep;discriminate|exact U'].
+exact New.
+eapply YaPF;[apply Keep;discriminate|exact X'].
+exact Coeff.
+eapply YaPF;[apply Keep;discriminate|exact M'].
+unfold Y7I;apply N.add_lt_mono_l,YaLL;assumption||lia.
- apply N.ltb_ge in Ord.
destruct(YaP9 entry last u_key v_key x1_key x2_key a b ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+exact New.
+eapply YaPE;[apply Keep;discriminate|exact V'].
+exact Coeff.
+eapply YaPF;[apply Keep;discriminate|exact Y'].
+eapply YaPF;[apply Keep;discriminate|exact M'].
+unfold Y7I;apply N.add_lt_mono_r,YaLL;assumption.
Qed.
End Qa23.
Module QhW.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbR QcT QPk Qa1c.
Local Opaque evaluate Yh.
Lemma YpV {F} (s t:state 64 F)p q:evaluate(Seq p q,s)=(None,t) ->exists mid,evaluate(p,s)=(None,mid) /\ evaluate(q,mid)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]mid];[discriminate|intro E;exists mid;auto].
Qed.
Lemma YaPK {F} key aux(s t:state 64 F)a:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yh ->YoG s key a ->YLU s aux ->YLU s(strlit "m") ->evaluate(YaLw key aux,s)=(None,t) ->exists n,YoG t key n/\ N.odd n=true/\ YaLJ n<=YaLJ a/\
YLU t aux/\ other_locals key aux s t.
Proof.
intros K D M Code(val&A&i&j&k&l& -> & <-)X Mod E.
destruct(YaOq key aux s t i j k l K D M Code A X Mod E)as(z0&z1&z2&z3&Z&Step&Xt&Keep).
destruct(YaOp _ _ Step)as[P[Odd Bound]].
exists(limbs_value[z0;z1;z2;z3]);split;[|auto].
exists(quad z0 z1 z2 z3);split;[exact Z|];exists z0,z1,z2,z3;auto.
Qed.
Theorem YaPL {F} (s t:state 64 F)a b:code s=Yh ->YaPD s a b ->evaluate(YaOr,s)=(None,t) ->exists i j,YaPD t i j/\ Y7I i j<Y7I a b.
Proof.
intros Code(U&V&X&Y&M)E;rewrite YaOv in E.
destruct(YpV _ _ _ _ E)as(st&Fst&E1);rewrite(YaOw YaOs eq_refl s st Fst)in E1.
destruct(YpV _ _ _ _ E1)as(st2&Snd&E2);rewrite(YaOw YaOt eq_refl s st2 Snd)in E2.
destruct(YpV _ _ _ _ E2)as(mid&Uloop&E3).
destruct(YpV _ _ _ _ E3)as(last&Vloop&Tail).
destruct(YaPK u_key x1_key s mid a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code U X M Uloop)as(i&Ui&Oi&Li&Xm&Keep).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:YoG mid v_key b)by(eapply YaPE;[apply Keep;discriminate|exact V]).
assert(Ym:YLU mid x2_key)by(eapply YaPF;[apply Keep;discriminate|exact Y]).
assert(Mm:YLU mid(strlit "m"))by(eapply YaPF;[apply Keep;discriminate|exact M]).
destruct(YaPK v_key x2_key mid last b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Cm Vm Ym Mm Vloop)as(j&Vj&Oj&Lj&Yt&Keep2).
assert(I:YaPD last i j).
{ repeat split;try assumption;first[eapply YaPE;[apply Keep2;discriminate|eassumption]|eapply YaPF;[apply Keep2;discriminate|eassumption]]. }
destruct(YaPJ last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)as(n&m&Out&Less);exists n,m;split;[exact Out|unfold Y7I in*;lia].
Qed.
Definition YaPM:=While(panLang.Const(n2w 1))YaOr.
Definition YaPN {F} (s:state 64 F)n:=mapped s/\ exists a b,YaPD s a b/\ n=1+Y7I a b.
Lemma YaPO {F} (s:state 64 F)key n:YoG s key n ->YLU s key.
Proof. intros(v&H&a&b&c&d& -> &N);exists a,b,c,d;exact H. Qed.
Lemma YaPP {F} (s:state 64 F)key n:YoG s key n ->n<2^256.
Proof. intros(v&H&a&b&c&d& -> & <-);exact(YaLY[a;b;c;d]). Qed.
Import Qjb.
Lemma YaPQ {F} a b:
(forall s t:state 64 F,evaluate(a,s)<>(Some panSem.Continue,t)) ->
(forall s t:state 64 F,evaluate(b,s)<>(Some panSem.Continue,t)) ->forall s t:state 64 F,evaluate(Seq a b,s)<>(Some panSem.Continue,t).
Proof.
intros A B s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]mid]eqn:R;[injection E as -> ->;exact(A _ _ R)|exact(B _ _ E)].
Qed.
Lemma YaPR {F} p:guard_returns p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]|vs|nm vs]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Lemma YaPS {F} :forall s t:state 64 F,evaluate(YaOr,s)<>(Some panSem.Continue,t).
Proof.
rewrite YaOv;repeat apply YaPQ;first[apply YaPR;reflexivity|apply YaIR|apply YEu;reflexivity].
Qed.
Lemma YaPT {F} price:YaP0=Some price ->forall(s:state 64 F)n,YaPN s n ->YbM s YaPM(YI YaPM+(YI YaPM+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(Ynt YI _ _(@YaPN F)price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u(M&a&b&Inv& ->)G NZ Clock Run ok.
split.
- destruct Inv as(U&V&X&Y&Mod).
intro j;exact(@YaP2 F price Q(dec_clock st)M(YaPO _ _ _ U) (YaPO _ _ _ V)X Y Mod z u _ Run ok).
- destruct z as[z|].
+destruct z;try lia;exfalso;exact(YaPS _ _ Run).
+destruct(YaPL(dec_clock st)u _ _(proj1 M)Inv Run)as(i&j&Next&Less).
exists(1+Y7I i j);split;[lia|];split;[exact(YQ _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition YaPU:=option_map(fun p=>let g:=YI YaPM in g+(g+p)*1023)YaP0.
Theorem YaPV {F} n:YaPU=Some n ->forall(s:state 64 F)a b,mapped s ->YaPD s a b ->YbM s YaPM n.
Proof.
intros Q s a b M I r t k E nt W;unfold YaPU in Q.
destruct YaP0 as[p|]eqn:P;[|discriminate Q];injection Q as<-.
assert(Inv:YaPN s(1+Y7I a b))by(split;[exact M|exists a,b;auto]).
pose proof(@YaPT F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YaLM 256 a b ltac:(lia) (YaPP _ _ _ U) (YaPP _ _ _ V))as Cap.
set(g:=YI YaPM)in*;change(Y7I a b<=1022)in Cap.
change(k<=g+(g+p)*1023);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QhW.
Module QhI.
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
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qa1f QN QQ Qe3 Qa1g Qio Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qat QbR QcT QPk Qa1c.
Local Opaque evaluate Yh.
Import QhW QaE QcS QbM QcB Qsz QoP.
Lemma YaPW {F} (s:state 64 F)key shape fn es tail a b:mapped s ->
(forall args p ls sh,extra.OPT_MMAP(eval s)es=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->let entry:=set_locals ls(dec_clock s)in QcT.YbM entry p a/\
forall ret u,evaluate(p,entry)=(Some(panSem.Return ret),u) ->QcT.YbM(set_var key ret(set_locals(locals s)u))tail b) ->QcT.YbM s(DecCall key shape fn es tail) (YI(DecCall key shape fn es tail)+(a+b)).
Proof.
intros M step r t k E ok W;rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|];rewrite ?fix_clock_evaluate in E.
destruct(step _ _ _ _ eq_refl L)as[Pay Cont].
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[out u]eqn:B.
assert(nt:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI p entry)as[j J];rewrite J in W.
pose proof(Pay _ _ _ B nt J)as H;destruct out as[out|];try destruct out;cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?st]=>destruct(YaL YI tail st)as[h Z];rewrite Z in W;destruct(evaluate(tail,st))as[res last]eqn:T;injection E as<- _;pose proof(Cont _ _ eq_refl res last h T ok Z)end;injection W as<-;lia.
Qed.
Import Qa0Y.
Definition inverse_body:=Yi guestFn_modinv_bin.
Definition YaPX:=match inverse_body with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition zero_test:=seq_head YaPX.
Definition YaPY:=seq_tail 1 YaPX.
Definition YaPZ:=seq_tail 1(drop_declarations YaPY).
Definition YaPa:=Yi guestFn_u256_is_zero.
Definition YaPb:=match YdL(YaW inverse_table)YaPa,YdL(YaW inverse_table)zero_test,YaPU,YdL(YaW inverse_table)YaPZ with|Some a,Some b,Some c,Some d=>Some(YI inverse_body+(a+(1+(b+declaration_work YaPY(1+(c+d))))))|_,_,_,_=>None end.
Lemma YHi(v0:v 64) :shape_of v0=Yg7 ->YaMO v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro Sh.
destruct vs as[|a vs];[discriminate Sh|];destruct vs as[|b vs];[discriminate Sh|];destruct vs as[|c vs];[discriminate Sh|];destruct vs as[|d vs];[discriminate Sh|];destruct vs;[|discriminate Sh].
destruct a as[[a]| | ],b as[[b]| | ],c as[[c]| | ],d as[[d]| | ];try discriminate Sh.
exists a,b,c,d;reflexivity.
Qed.
Lemma YaPc {F} key sh e p(s:state 64 F)n:
(forall v,eval s e=Some v ->shape_of v=sh ->QcT.YbM(set_var key v s)p n) ->QcT.YbM s(Dec key sh e p) ((1+operand_steps e)+n).
Proof.
intros step r t k E ok W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:S|];try solve[injection W as<-;cbn[YI];lia].
apply bool_decide_spec in S.
destruct(YaL YI p(set_var key v s))as[h H].
rewrite<-Ya7 in W;change(Yji(YI(Dec key sh e p)) (source_work YI p(set_var key v s))=Some k)in W;rewrite H in W.
destruct(evaluate(p,set_locals(locals s|+ (key,v))s))as[res u]eqn:R;injection E as<- _.
pose proof(step v eq_refl(eq_sym S)res u h R ok H);injection W as<-;apply N.add_le_mono_l;assumption.
all:injection W as<-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
Fixpoint checked_declarations {F} (s:state 64 F) (p:prog 64) (P:state 64 F->Prop) :=match p with Dec key sh e tail=>forall v,eval s e=Some v ->shape_of v=sh ->checked_declarations(set_var key v s)tail P|_=>P s end.
Lemma checked_prefix {F} p(s:state 64 F)n:checked_declarations s p(fun u=>QcT.YbM u(drop_declarations p)n) ->QcT.YbM s p(declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun h=>h).
cbn[checked_declarations drop_declarations declaration_work];intro H;apply YaPc;intros v E Sh;apply(IH p _(H v E Sh)).
Qed.
Lemma YaPd {F} (s:state 64 F) (P:state 64 F->Prop) :mapped s ->
(forall u a b,mapped u ->YaPD u a b ->P u) ->checked_declarations s YaPY P.
Proof.
intros M use;cbn[YaPY seq_tail YaPX inverse_body Yi guestFn_modinv_bin body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(YHi v Sv)as(a&b&c&d& ->).
destruct(YHi w Sw)as(e&f&g&h& ->).
cbn[eval set_var set_locals locals]in Bw;rewrite FLOOKUP_UPDATE in Bw.
change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in Bw.
injection Iv as<-;injection Jv as<-.
apply(use _(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));[exact M|].
repeat split.
- exists(quad a b c d);split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists a,b,c,d;auto].
- exists(quad e f g h);split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists e,f,g,h;auto].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0);unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists e,f,g,h;unfold Yir;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Bw.
Qed.
Lemma YaPe {F} price:YaPb=Some price ->forall(s:state 64 F),mapped s ->QcT.YbM s inverse_body price.
Proof.
intros Q s M;unfold YaPb in Q.
destruct(YdL _ YaPa)as[a|]eqn:Z;[|discriminate Q].
destruct(YdL _ zero_test)as[b|]eqn:T;[|discriminate Q].
destruct YaPU as[c|]eqn:Loop;[|discriminate Q].
destruct(YdL _ YaPZ)as[d|]eqn:D;[|discriminate Q].
injection Q as<-;apply(YaPW s(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YaPX a(1+(b+declaration_work YaPY(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Yg7)],(YaPa,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split.
- intros r t k;exact(@Ye8 F _ YaOy _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YQ _ entry u _ E M).
change(QcT.YbM st(Seq zero_test YaPY) (1+(b+declaration_work YaPY(1+(c+d))))).
apply YsL;[intros r t k;exact(@Ye8 F _ YaOy _ _ T st r t k Mu)|].
intros v Test;rewrite(YaOw zero_test eq_refl st v Test).
apply checked_prefix;apply YaPd;[exact Mu|].
intros mid n m Mm I;change(QcT.YbM mid(Seq YaPM YaPZ) (1+(c+d))).
apply YsL;[exact(@YaPV F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Ye8 F _ YaOy _ _ D last r t k(YQ _ _ _ _ R Mm)).
Qed.
Example checked_modinv:YaPb=Some 96947719.
Proof. vm_compute;reflexivity. Qed.
Import Qqd.
Definition YaPf:=96947719.
Definition YaPg(m:QcL.Yos) :=m|+ (strlit "modinv_bin",YaPf).
Lemma YaPh {F} m: @Ydt F(YaW m) -> @Ydt F(YaW(YaPg m)).
Proof.
intro Env;assert(Decl:FLOOKUP Yh(strlit "modinv_bin")=Some([(strlit "a",Yg7);(strlit "m",Yg7)],(inverse_body,Yg7)))by(vm_compute;reflexivity).
apply(Ymx _ _ _ _ _ _ Env Decl).
intros s r t k M;exact(@YaPe F YaPf checked_modinv s M r t k).
Qed.
End QhI.
Module Ql2.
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
Import QT QU QGJ Qyo Qio Qa21 QN QaO.
Local Opaque evaluate.
Open Scope N_scope.
Import Qa22 Qa1L QQ QbM Qat QaE QcT Qdf QbR QhI QoP Qv8 QdP.
Import SourceSemantics.
Definition YaPi:=Yi guestFn_is_zero_bytes.
Definition after_zero:=match YaPA with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition YvH(_:mlstring):option N:=None.
Lemma Yza {F}:@Ydt F YvH.
Proof. intros f a p sh n L H;discriminate H. Qed.
Local Opaque Yh.
Lemma YaPj {F} (s:state 64 F)w:mapped s ->Ya s(strlit "n")w ->QcT.YbM s YaPi(9+32*w2n w).
Proof.
intros M H r t k E ok W.
pose proof(@YaIe F 32 YvH Yza YaPi 9 eq_refl eq_refl s r t k M E ok W)as Cost.
pose proof(Ya0Q s w H)as Iter;change(clock s<=w2n w+clock(snd(evaluate(YaPi,s))))in Iter;rewrite E in Iter;cbn in Iter;lia.
Qed.
Lemma YaPk {F}:@Yci F YI YaPA(7+(1033+6)).
Proof.
intros s r t k M;unfold YaPA;cbn[Yi guestFn_fq_poly_deg body].
refine(YaPW s _ _ _ _ _ 1033 6 M _ r t k).
intros args p ls sh A L entry.
cbn[extra.OPT_MMAP]in A;destruct(eval s(Op Add _))as[ptr|]eqn:Ptr;[|discriminate A].
injection A as<-.
assert(D:FLOOKUP Yh(strlit "is_zero_bytes")=Some([(strlit "p",One);(strlit "n",One)],(YaPi,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk in L end;[|discriminate L].
injection L as<- SL<-;subst ls;split.
- apply(YaPj entry(n2w 32)M);change(FLOOKUP((FEMPTY|+ (strlit "p",ptr)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity.
- intros ret u Run o z j;apply(@Ye8 F YvH Yza after_zero 6 eq_refl).
exact(YQ _ entry u _ Run M).
Qed.
Lemma YaPl {F}:@Yci F YI YaPB 1051.
Proof.
intros s r t k M;apply(YHh(Yw3 Y9H)YaPA 4(7+(1033+6))s M);[|exact YaPk].
intros o u j;exact(@Ye8 F YvH Yza(Yw3 Y9H)4 eq_refl s o u j M).
Qed.
Definition YaPm:=panLang.Return(Op Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]):prog 64.
Definition YaPn n:=2+(1+((4+(4+1051)*n)+4)).
Theorem YaPo {F} (s:state 64 F)w:mapped s ->Ya s(strlit "n")w ->QcT.YbM s(Yi guestFn_fq_poly_deg) (YaPn(w2n w)).
Proof.
intros M Len r t k E ok W;unfold YaPn.
change(Yi guestFn_fq_poly_deg)with(Dec Y9H One(Var Local(strlit "n")) (Seq YaPC YaPm))in E,W.
refine(Yq4 _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s) (strlit "n")=Some v)in Init;rewrite Len in Init;injection Init as<-.
set(entry:=set_var Y9H(ValWord w)s).
apply(YHh YaPC YaPm _ 4 entry M).
- intros res last j Run nt J;pose proof(YaKM Y9H YaPA 1051 eq_refl(@YaPl F)entry res last j M Run nt J)as Cost.
assert(I:Ya entry Y9H w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(Ywj _ _ _ _ I)in Cost;exact Cost.
- exact(@Ye8 F YvH Yza YaPm 4 eq_refl).
Qed.
End Ql2.
Module Qa24.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import ast.
Import panLang.
Import Ast.
Import QT.
Open Scope N_scope.
Definition base32:N:=2^32.
Definition YaPp:list N:=[3632069959;1008765974;1752287885;2541841041;2172737629;3092268470;3778125865;811880050].
Definition Yhs:N:=List.fold_right(fun x r=>x+base32*r)0 YaPp.
Definition YaPq:N:=3834012553.
Definition reg(name:string):exp 64:=Var Local(strlit name).
Definition literal n:exp 64:=panLang.Const(n2w n).
Definition low32 x:=Op And[x;literal(base32-1)].
Definition high32 x:=panLang.Shift Lsr x(literal 32).
Definition product32 x y:=Panop Mul[x;y]:exp 64.
Definition assign(name:string)e:=Assign Local(strlit name)e:prog 64.
Definition input_a:=["a0";"a1";"a2";"a3";"a4";"a5";"a6";"a7"].
Definition input_b:=["b0";"b1";"b2";"b3";"b4";"b5";"b6";"b7"].
Definition factors:=["m0";"m1";"m2";"m3";"m4";"m5";"m6";"m7"].
Definition outputs:=["u0";"u1";"u2";"u3";"u4";"u5";"u6"].
Definition YH7(xs:list string)i:=List.nth i xs "".
Definition YaPr x y:list(prog 64):=
[assign "pr" (product32 x y);assign "L" (Op Add[reg "L";low32(reg "pr")]);assign "H" (Op Add[reg "H";high32(reg "pr")])].
Definition diagonal(col:nat) (eligible:nat->nat->bool) (term:nat->nat->list(prog 64)):=List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col&&Nat.ltb j 8&&eligible i j)%bool then term i j else[]) (List.seq 0 8).
Definition YaPs col:=diagonal col(fun _ _=>true)
(fun i j=>YaPr(reg(YH7 input_a i)) (reg(YH7 input_b j))).
Definition YaPt col:=diagonal col(fun _ j=>negb(Nat.eqb j 0))
(fun i j=>YaPr(reg(YH7 factors i)) (literal(List.nth j YaPp 0))).
Definition YaPu col:=let m:=YH7 factors col in[assign "dg" (low32(reg "col"));assign m(low32(product32(reg "dg") (literal YaPq)));assign "pr" (product32(reg m) (literal 3632069959));assign "col2" (Op Add[reg "dg";low32(reg "pr")]);assign "c" (Op Add[high32(reg "col");reg "H";high32(reg "col2");high32(reg "pr")])].
Definition YaPv col:=
[assign(YH7 outputs(col-8)%nat) (low32(reg "col"));assign "c" (Op Add[high32(reg "col");reg "H"])].
Definition YaPw col:=YaPs col++YaPt col++ [assign "col" (Op Add[reg "L";reg "c"])] ++
(if Nat.ltb col 8 then YaPu col else YaPv col) ++ [assign "L" (literal 0);assign "H" (literal 0)].
Fixpoint assignment_tail(p:prog 64):prog 64:=match p with Seq(Assign Local _ _)tail=>assignment_tail tail|_=>p end.
Fixpoint after_inputs(p:prog 64):prog 64:=match p with Dec _ _ _ tail=>after_inputs tail|_=>p end.
Definition accumulator:=after_inputs(Yi guestFn_fq_mul).
Definition YaPx:=assignment_tail accumulator.
Theorem YaPy:accumulator=List.fold_right(@Seq 64)YaPx(List.flat_map YaPw(List.seq 0 15)).
Proof. vm_compute;reflexivity. Qed.
End Qa24.
Module Qa25.
Import Base.
Import Qa24.
Import panLang.
Open Scope N_scope.
Definition YDx x:=x mod base32.
Definition YZD x:=x/base32.
Definition YaPz x:=YDx(YDx x*YaPq).
Definition YaQ0 x:=YaPz x*3632069959.
Lemma YaQ1 x:x=YDx x+base32*YZD x.
Proof. unfold YDx,YZD;pose proof(N.div_mod x base32 ltac:(discriminate));lia. Qed.
Lemma YaQ2 x:YDx x<base32.
Proof. apply N.mod_lt;discriminate. Qed.
Lemma YaQ3 x:YDx(YDx x+YDx(YaQ0 x))=0.
Proof.
unfold YDx,YaQ0,YaPz,YDx.
set(d:=x mod base32).
rewrite(N.Div0.mul_mod_idemp_l(d*YaPq)3632069959 base32).
rewrite N.Div0.add_mod_idemp_r.
replace(d+d*YaPq*3632069959)with(d*(1+3632069959*YaPq))by ring.
rewrite(N.Div0.mul_mod d(1+3632069959*YaPq)base32).
change((1+3632069959*YaPq)mod base32)with 0;rewrite N.mul_0_r;reflexivity.
Qed.
Definition YaQ4 l h carry:=let col:=l+carry in let pr:=YaQ0 col in
YZD col+h+YZD(YDx col+YDx pr)+YZD pr.
Definition YaQ5 l h carry:=YZD(l+carry)+h.
Lemma YaQ6 l h carry:l+base32*h+carry+YaQ0(l+carry)=base32*YaQ4 l h carry.
Proof.
set(col:=l+carry);pose proof(YaQ1 col);pose proof(YaQ1(YaQ0 col));pose proof(YaQ1(YDx col+YDx(YaQ0 col)))as S.
rewrite YaQ3 in S;unfold YaQ4;fold col;unfold base32 in*;lia.
Qed.
Lemma YaQ7 l h carry:l+base32*h+carry=YDx(l+carry)+base32*YaQ5 l h carry.
Proof. pose proof(YaQ1(l+carry));unfold YaQ5,base32 in*;lia. Qed.
Fixpoint column_parts(products:list N):N*N:=match products with[]=>(0,0)|p::ps=>let '(l,h):=column_parts ps in(YDx p+l,YZD p+h)end.
Lemma YaQ8 ps:let '(l,h):=column_parts ps in
List.fold_right N.add 0 ps=l+base32*h.
Proof.
induction ps as[|p ps IH];[reflexivity|];cbn[column_parts List.fold_right];destruct(column_parts ps)as[l h].
pose proof(YaQ1 p);unfold base32 in*;lia.
Qed.
Lemma YaQ9 ps:List.Forall(fun x=>x<base32*base32)ps ->let '(l,h):=column_parts ps in let n:=N.of_nat(List.length ps)in l<=n*(base32-1) /\ h<=n*(base32-1).
Proof.
intro H;induction H as[|p ps P _ IH];[split;reflexivity|];cbn[column_parts List.length];destruct(column_parts ps)as[l h].
rewrite Nat2N.inj_succ;destruct IH;pose proof(YaQ2 p).
assert(YZD p<base32)by(apply N.div_lt_upper_bound;[discriminate|exact P]).
unfold base32 in*;lia.
Qed.
 
Lemma YaQA l h carry:l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->let col:=l+carry in let pr:=YaQ0 col in
col<base32*base32/\ pr<base32*base32/\ YDx col+YDx pr<base32*base32/\
YaQ4 l h carry<32*base32/\ YaQ5 l h carry<32*base32.
Proof.
intros L H C col pr.
assert(P:pr<base32*base32).
{ unfold pr,YaQ0,YaPz;pose proof(YaQ2(YDx col*YaPq));unfold base32 in*;lia. }
pose proof(YaQ2 col)as D;pose proof(YaQ2 pr)as R.
assert(Col:col<47*base32)by(unfold col,base32 in*;lia).
assert(Ch:YZD col<47)by(apply N.div_lt_upper_bound;[discriminate|rewrite N.mul_comm;exact Col]).
assert(Ph:YZD pr<base32)by(apply N.div_lt_upper_bound;[discriminate|exact P]).
assert(Dh:YZD(YDx col+YDx pr)<2)by(apply N.div_lt_upper_bound;[discriminate|unfold base32 in*;lia]).
unfold YaQ4,YaQ5;fold col pr;unfold base32 in*;repeat split;lia.
Qed.
End Qa25.
Module Qa26.
Import Base.
Open Scope N_scope.
 
Definition YaQB m p r:=if r<? m-p then 1 else 0.
Definition YaQC p r:=if r<? p then 0 else 1.
Lemma YaQD m p r r' carry debt:0<p ->p<m ->m<=2*p ->r<m ->r'<m ->carry<=1 ->0<debt ->r+p=r'+carry*m ->2*(debt-carry)+YaQB m p r' <2*debt+YaQB m p r.
Proof.
intros P M Half R R' C D Eqn.
destruct carry as[|[x|x|]];try lia.
- change(r+p=r'+0)in Eqn;unfold YaQB.
destruct(N.ltb_spec r(m-p)),(N.ltb_spec r' (m-p));lia.
- unfold YaQB;destruct(r<? m-p),(r' <? m-p);lia.
Qed.
Lemma YaQE m p r r' borrow excess:0<p ->p<m ->m<=2*p ->r<m ->r'<m ->borrow<=1 ->0<excess ->r+borrow*m=r'+p ->2*(excess-borrow)+YaQC p r' <2*excess+YaQC p r.
Proof.
intros P M Half R R' B E Eqn.
destruct borrow as[|[x|x|]];try lia.
- change(r+0=r'+p)in Eqn;unfold YaQC.
destruct(N.ltb_spec r p),(N.ltb_spec r' p);lia.
- unfold YaQC;destruct(r<? p),(r' <? p);lia.
Qed.
Import words.
Import string.
Import mlstring.
Import Qa1e.
Import panSem.
Import Ast.
Import Qa1b Qa1c Qa1d Qa1f QT.
Definition YaQF:list(word 64) :=
[n2w 18446744073709551615;n2w 4294967295;n2w 0;n2w 18446744069414584321].
Definition YaQG:=limbs_value YaQF.
Definition YT7:=2^256.
Lemma YaQH:0<YaQG/\ YaQG<YT7/\ YT7<=2*YaQG.
Proof. vm_compute;intuition congruence. Qed.
Theorem YaQI {F} (s t:state 64 F)a b c d ret excess:let xs:=[a;b;c;d]in
Yir s(strlit "a")xs ->Yir s(strlit "b")YaQF ->evaluate(Yi guestFn_u256_sub,s)=(Some(panSem.Return ret),t) ->0<excess ->exists rs,ret=packed rs/\
let r:=limbs_value xs in let next:=limbs_value rs in
let borrow:=if r<? YaQG then 1 else 0 in
2*(excess-borrow)+YaQC YaQG next<2*excess+YaQC YaQG r.
Proof.
intros xs A B Run E;unfold YaQF in B.
destruct(YaLi s t a b c d _ _ _ _ ret A B Run)as(rs&k&chain&out).
exists rs;split;[exact out|].
destruct(YaLZ _ _ _ _ _ chain ltac:(reflexivity))as(K&Mod&Bal).
change(limb_modulus rs=YT7)in Mod.
change(limbs_value rs+YT7*w2n k+YaQG+1=limbs_value xs+YT7+1)in Bal.
pose proof(YaLY rs)as Next;rewrite Mod in Next.
assert(Start:limbs_value xs<YT7)by exact(YaLY xs).
destruct YaQH as(P&M&Half).
apply YaQE with(m:=YT7);try assumption.
- destruct(_<? _);lia.
- destruct(N.ltb_spec(limbs_value xs)YaQG);destruct(N.eq_dec(w2n k)0)as[Z|Z];first[rewrite Z,N.mul_0_r in Bal;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Bal;lia].
Qed.
End Qa26.
Module Qa27.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa26 Qa1f.
Local Opaque evaluate.
Lemma YaQJ(a b c r k:word 64) :w2n c<=1 ->word_add_carry a b c=(r,k) ->w2n k<=1/\ w2n r+radix*w2n k=w2n a+w2n b+w2n c.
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
- apply N.leb_le in D;change(1<=1/\ w2n(n2w s:word 64)+radix*1=s).
rewrite w2n_n2w;change(dimword 64)with radix.
replace(s mod radix)with(s-radix);[lia|apply N.mod_unique with(q:=1);unfold s,radix in*;lia].
- apply N.leb_gt in D;change(0<=1/\ w2n(n2w s:word 64)+radix*0=s).
rewrite w2n_n2w,N.mod_small by exact D;lia.
Qed.
Theorem YaQK {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3:Yir s(strlit "a") [a0;a1;a2;a3] ->Yir s(strlit "b") [b0;b1;b2;b3] ->exists r0 r1 r2 r3 k,fst(evaluate(Yi guestFn_u256_add_carry,s))=Some(panSem.Return(packed[r0;r1;r2;r3;k])) /\ w2n k<=1/\
limbs_value[a0;a1;a2;a3]+limbs_value[b0;b1;b2;b3]=limbs_value[r0;r1;r2;r3]+YT7*w2n k.
Proof.
unfold Yir;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;split;[|destruct(YaQJ a0 b0(n2w 0)r0 k0 ltac:(change(0<=1);lia)L0)as[C0 B0];destruct(YaQJ _ _ _ _ _ C0 L1)as[C1 B1];destruct(YaQJ _ _ _ _ _ C1 L2)as[C2 B2];destruct(YaQJ _ _ _ _ _ C2 L3)as[C3 B3];split;[exact C3|change(w2n(n2w 0:word 64))with 0 in B0;cbn[limbs_value];unfold radix in*;unfold YT7;change(2^256)with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia]].
cbn[Yi guestFn_u256_add_carry body];fold YaLc.
erewrite(YaM3 _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|Yle|Yle|Yle|exact L0].
erewrite(YaM3 _ _ _ _ _ _ a1 b1 k0 r1 k1);[|Yle|Yle|Yle|exact L1].
erewrite(YaM3 _ _ _ _ _ _ a2 b2 k1 r2 k2);[|Yle|Yle|Yle|exact L2].
erewrite(YaM3 _ _ _ _ _ _ a3 b3 k2 r3 k3);[|Yle|Yle|Yle|exact L3].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP YaLd set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa27.
Module Qa28.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c.
Open Scope N_scope.
Import Qa1d Qa1e Qa26 Qa1f.
Local Opaque evaluate.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yh.
Import asm.
Definition nx:=strlit "x". Definition nn:=strlit "n".
Definition YaQL k:exp 64:=panLang.Shift ast.Lsr(Var Local nx) (panLang.Const(n2w k)).
Definition YaQM k:prog 64:=If(Cmp NotEqual(YaQL k) (panLang.Const(n2w 0)))
(Seq(Assign Local nn(Op Add[Var Local nn;panLang.Const(n2w k)])) (Assign Local nx(YaQL k)))panLang.Skip.
Lemma YaQN {F} (s:state 64 F)k x:k<64 ->Ya s nx x ->eval s(YaQL k)=Some(ValWord(word_lsr x k)).
Proof.
intros L X;cbn[YaQL eval];unfold Ya in X;rewrite X;change(option_map ValWord(wordLang.word_sh ast.Lsr x(w2n(n2w k:word 64)))=Some(ValWord(word_lsr x k)));unfold wordLang.word_sh;rewrite w2n_n2w.
rewrite N.mod_small by(change(k<18446744073709551616);lia).
change(dimindex 64)with 64;rewrite(proj2(N.leb_gt _ _)L),Bool.andb_false_r;reflexivity.
Qed.
Lemma YaQO {F} (s:state 64 F)key w v:Ya s key w ->is_valid_value s Local key(ValWord v)=true.
Proof. intro W;unfold is_valid_value;cbn[lookup_kvar];unfold Ya in W;rewrite W;apply bool_decide_spec;reflexivity. Qed.
Lemma YaQP {F} (s:state 64 F)k x n:k<64 ->Ya s nx x ->Ya s nn n ->evaluate(YaQM k,s)=(None,if decide(word_lsr x k=n2w 0)then s
else set_var nx(ValWord(word_lsr x k)) (set_var nn(ValWord(n+n2w k)%w)s)).
Proof.
intros L X Nn;unfold YaQM;rewrite evaluate_eqn;cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual(YaQL k) (panLang.Const(n2w 0)))=Some(ValWord(if decide(word_lsr x k=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold(eval s(YaQL k));rewrite(YaQN s k x L X).
cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);repeat destruct(decide _);congruence||reflexivity. }
rewrite G;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb];[rewrite evaluate_eqn;reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _));cbn[evaluate_body eval extra.OPT_MMAP];unfold Ya in Nn;rewrite Nn.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
change(match(if is_valid_value s Local nn(ValWord(n+(n2w k+n2w 0))%w)then(None,set_var nn(ValWord(n+(n2w k+n2w 0))%w)s)else(Some(@Error 64),s))with(None,u)=>evaluate(Assign Local nx(YaQL k),u)|(r,u)=>(r,u)end=(None,set_var nx(ValWord(word_lsr x k)) (set_var nn(ValWord(n+n2w k)%w)s))).
rewrite(proj1 WORD_ADD_0).
rewrite(YaQO s nn _ _ Nn).
set(st:=set_var nn(ValWord(n+n2w k)%w)s).
assert(X':Ya st nx x)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact X).
change(evaluate(Assign Local nx(YaQL k),st)=(None,set_var nx(ValWord(word_lsr x k))st)).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(YaQN st k x L X'),(YaQO st nx _ _ X');reflexivity.
Qed.
Definition bit_state {F} (s:state 64 F)width:=exists x n,Ya s nx x/\ Ya s nn n/\ w2n x<2^width/\ w2n n+width<=64.
Lemma YaQQ {F} (s:state 64 F)k:0<k<64 ->bit_state s(k+k) ->exists t,evaluate(YaQM k,s)=(None,t) /\ bit_state t k.
Proof.
intros[P L] (x&n&X&Nn&bound&count);rewrite(YaQP s _ _ _ L X Nn).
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
Fixpoint bit_stages(ks:list N):prog 64:=match ks with[]=>bit_return|k::rest=>Seq(YaQM k) (bit_stages rest)end.
Lemma YaQR {F} (s t:state 64 F)v:bit_state s 1 ->evaluate(bit_return,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<=64.
Proof.
intros(x&n&X&Nn&B&C)E;unfold bit_return in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;unfold Ya in X,Nn;rewrite X,Nn in E.
change((Some(panSem.Return(ValWord(n+(x+n2w 0))%w)),empty_locals s)=(Some(panSem.Return v),t))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<- _;eexists;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w;change(2^1)with 2 in B;rewrite N.mod_small;[lia|change(w2n n+w2n x<18446744073709551616);lia].
Qed.
Lemma YaQS {F} (s t:state 64 F)v k ks:0<k<64 ->bit_state s(k+k) ->evaluate(bit_stages(k::ks),s)=(Some(panSem.Return v),t) ->exists u,bit_state u k/\ evaluate(bit_stages ks,u)=(Some(panSem.Return v),t).
Proof.
intros R S E;destruct(YaQQ s k R S)as(u&Step&Post);cbn[bit_stages]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Step in E;eauto.
Qed.
Lemma YaQT {F} (s t:state 64 F)x v:Ya s nx x ->evaluate(Yi guestFn_bit_length64,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<=64.
Proof.
intros X;change(Yi guestFn_bit_length64)with(Dec nn One(panLang.Const(n2w 0)) (bit_stages[32;16;8;4;2;1])).
rewrite evaluate_eqn;cbn[evaluate_body eval];cbn iota.
set(start:=set_var nn(ValWord(n2w 0))s).
match goal with|- context[bool_decide ?P]=>assert(V:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite V end.
change(set_locals(locals s|+ (nn,ValWord(n2w 0)))s)with start.
destruct(evaluate(bit_stages[32;16;8;4;2;1],start))as[r endst]eqn:E.
change((r,set_locals(res_var(locals endst) (nn,FLOOKUP(locals s)nn))endst)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<=64);intros[= ->_].
assert(S:bit_state start 64).
{ exists x,(n2w 0);unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;[exact X|exact(w2n_lt x)|reflexivity]. }
let H:=fresh "stages" in rename E into H;do 6(lazymatch type of H with evaluate(bit_stages(?k::?ks),?st)=_=>let u:=fresh "st" in let V:=fresh "bounds" in let R:=fresh "rest" in destruct(YaQS st endst v k ks ltac:(lia)S H)as(u&V&R);clear S H;rename V into S,R into H end);exact(YaQR _ _ _ S H).
Qed.
End Qa28.
Module Qa29.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Definition YqW {F} (s:state 64 F)key n:=Ya s(strlit key) (n2w n).
Definition YY0 {F} key n(s:state 64 F):=set_var(strlit key) (ValWord(n2w n))s.
Lemma YaQU {F} k n(s:state 64 F):YqW(YY0 k n s)k n.
Proof. unfold YqW,YY0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaQV {F} k j m n(s:state 64 F):strlit k<>strlit j ->YqW s j m ->YqW(YY0 k n s)j m.
Proof. unfold YqW,YY0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaQW {F} (s:state 64 F)key e old n tail:YqW s key old ->eval s e=Some(ValWord(n2w n)) ->evaluate(Seq(assign key e)tail,s)=evaluate(tail,YY0 key n s).
Proof.
intros V E;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(assign _ _));cbn[assign evaluate_body].
rewrite E,(YaQO s _ _ _ V);reflexivity.
Qed.
Lemma YaQX n:n<base32*base32 ->w2n(n2w n:word 64)=n.
Proof. intros H;rewrite w2n_n2w;apply N.mod_small,H. Qed.
Lemma YaQY {F} (s:state 64 F)x y a b:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->a<base32*base32 ->b<base32*base32 ->eval s(product32 x y)=Some(ValWord(n2w(a*b))).
Proof. intros X Y A B;cbn[product32 eval extra.OPT_MMAP];rewrite X,Y;change(Some(ValWord(word_mul(n2w a:word 64) (n2w b)))=Some(ValWord(n2w(a*b))));unfold word_mul;rewrite !YaQX by assumption;reflexivity. Qed.
Lemma sum_value {F} (s:state 64 F)x y a b:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->a<base32*base32 ->b<base32*base32 ->eval s(Op Add[x;y])=Some(ValWord(n2w(a+b))).
Proof. intros X Y A B;cbn[eval extra.OPT_MMAP];rewrite X,Y;change(Some(ValWord((n2w a:word 64)+(n2w b+n2w 0))%w)=Some(ValWord(n2w(a+b))));rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite !YaQX by assumption;reflexivity. Qed.
Lemma YaQZ {F} (s:state 64 F)e n:eval s e=Some(ValWord(n2w n)) ->n<base32*base32 ->eval s(low32 e)=Some(ValWord(n2w(YDx n))).
Proof.
intros E Fits;cbn[low32 literal eval extra.OPT_MMAP];rewrite E;change(Some(ValWord(word_and(n2w n:word 64) (n2w 4294967295)))=Some(ValWord(n2w(YDx n)))).
unfold word_and;rewrite(YaQX n Fits);change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma high_value {F} (s:state 64 F)e n:eval s e=Some(ValWord(n2w n)) ->n<base32*base32 ->eval s(high32 e)=Some(ValWord(n2w(YZD n))).
Proof.
intros E Fits;cbn[high32 literal eval];rewrite E;change(Some(ValWord(word_lsr(n2w n:word 64)32))=Some(ValWord(n2w(YZD n)))).
f_equal;f_equal;apply word_eq_w2n;rewrite w2n_lsr,(YaQX n Fits);rewrite YaQX;[reflexivity|unfold YZD;apply N.div_lt_upper_bound;[discriminate|unfold base32 in*;lia]].
Qed.
Definition YaQa {F} (s:state 64 F)p l h:=YY0 "H" (h+YZD p) (YY0 "L" (l+YDx p) (YY0 "pr" p s)).
Theorem YaQb {F} (s:state 64 F)x y a b old l h tail:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->a<base32 ->b<base32 ->l<base32*base32 ->h<base32*base32 ->YqW s "pr" old ->YqW s "L" l ->YqW s "H" h ->evaluate(List.fold_right(@Seq 64)tail(YaPr x y),s)=evaluate(tail,YaQa s(a*b)l h).
Proof.
intros X Y A B L H P Lv Hv.
assert(Fits:a*b<base32*base32)by(apply N.mul_lt_mono;assumption).
assert(Low:YDx(a*b)<base32*base32)by(pose proof(YaQ2(a*b));unfold base32 in*;lia).
assert(High:YZD(a*b)<base32*base32)by(assert(YZD(a*b)<base32)by(apply N.div_lt_upper_bound;[discriminate|exact Fits]);unfold base32 in*;lia).
cbn[YaPr List.fold_right];rewrite(YaQW _ _ _ _ _ _ P(YaQY _ _ _ _ _ X Y ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia))).
set(s1:=YY0 "pr" (a*b)s).
assert(L1:YqW s1 "L" l)by(apply YaQV;[discriminate|exact Lv]).
rewrite(YaQW _ _ _ _ _ _ L1(sum_value s1(reg "L")_ l _ L1(YaQZ s1(reg "pr")_(YaQU _ _ _)Fits)L Low)).
set(s2:=YY0 "L" (l+YDx(a*b))s1).
assert(H2:YqW s2 "H" h)by(apply YaQV;[discriminate|apply YaQV;[discriminate|exact Hv]]).
assert(P2:YqW s2 "pr" (a*b))by(apply YaQV;[discriminate|apply YaQU]).
rewrite(YaQW _ _ _ _ _ _ H2(sum_value s2(reg "H")_ h _ H2(high_value s2(reg "pr")_ P2 Fits)H High));reflexivity.
Qed.
End Qa29.
Module Qa2A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29.
Lemma YaQc {F} (s:state 64 F)x y z t a b c d:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->eval s z=Some(ValWord(n2w c)) ->eval s t=Some(ValWord(n2w d)) ->eval s(Op Add[x;y;z;t])=Some(ValWord(n2w(a+b+c+d))).
Proof.
intros X Y Z T;cbn[eval extra.OPT_MMAP];rewrite X,Y,Z,T.
change(Some(ValWord((n2w a:word 64)+(n2w b+(n2w c+(n2w d+n2w 0))))%w)=Some(ValWord(n2w(a+b+c+d)))).
rewrite(proj1 WORD_ADD_0),!word_add_n2w;replace(a+(b+(c+d)))with(a+b+c+d)by lia;reflexivity.
Qed.
Definition YaQd {F} (s:state 64 F)factor l h carry:=let col:=l+carry in let dg:=YDx col in let f:=YaPz col in let pr:=YaQ0 col in
YY0 "c" (YaQ4 l h carry)
(YY0 "col2" (dg+YDx pr) (YY0 "pr" pr(YY0 factor f(YY0 "dg" dg s)))).
Definition YaQe:=["pr";"L";"H";"col";"col2";"dg";"c"].
Definition YaQf key:=forall j,List.In j YaQe ->strlit key<>strlit j.
Lemma YaQg k:(k<8)%nat ->YaQf(YH7 factors k).
Proof.
intros Bound;do 8(destruct k as[|k];[unfold YaQf,YaQe;cbn[List.In];intros j H;repeat destruct H as[<-|H];discriminate||contradiction|]);lia.
Qed.
Lemma YaQh k:(8<=k<15)%nat ->YaQf(YH7 outputs(k-8)).
Proof.
intros Bound;assert(D:(k-8<7)%nat)by lia;generalize(k-8)%nat D;intros n Nn;do 7(destruct n as[|n];[unfold YaQf,YaQe;cbn[List.In];intros j H;repeat destruct H as[<-|H];discriminate||contradiction|]);lia.
Qed.
Ltac other_key Sep:=first[discriminate|apply Sep;unfold YaQe;cbn[List.In];tauto|apply not_eq_sym;apply Sep;unfold YaQe;cbn[List.In];tauto].
Ltac slot Sep:=first[assumption|apply YaQU|apply YaQV;[other_key Sep|slot Sep]].
Theorem YaQi {F} (s:state 64 F)k l h carry oldf oldp oldd old2 tail:
(k<8)%nat ->l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->YqW s "col" (l+carry) ->YqW s "H" h ->YqW s "c" carry ->YqW s "pr" oldp ->YqW s "dg" oldd ->YqW s "col2" old2 ->YqW s(YH7 factors k)oldf ->evaluate(List.fold_right(@Seq 64)tail(YaPu k),s)=evaluate(tail,YaQd s(YH7 factors k)l h carry).
Proof.
intros K L H C Col HH CC Pr Dg Col2 Factor;pose proof(YaQg k K)as Sep.
set(f:=YH7 factors k)in*;set(n:=l+carry)in*.
destruct(YaQA l h carry L H C)as(Fits&Pfit&Sfit&Cout&_).
fold n in Fits,Pfit,Sfit.
assert(DF:YDx n*YaPq<base32*base32)by(apply N.mul_lt_mono;[apply YaQ2|vm_compute;reflexivity]).
assert(Lo:forall x,YDx x<base32*base32)by(intro x;pose proof(YaQ2 x);unfold base32 in*;lia).
cbn[YaPu List.fold_right];fold f.
rewrite(YaQW _ _ _ _ _ _ Dg(YaQZ s(reg "col")n Col Fits)).
set(s1:=YY0 "dg" (YDx n)s).
assert(F1:YqW s1 f oldf)by(unfold s1;slot Sep).
rewrite(YaQW _ _ _ _ _ _ F1(YaQZ s1 _ _(YaQY s1(reg "dg") (literal YaPq)_ _(YaQU _ _ _)eq_refl(Lo n)ltac:(vm_compute;reflexivity))DF)).
change(YDx(YDx n*YaPq))with(YaPz n).
set(s2:=YY0 f(YaPz n)s1).
assert(P2:YqW s2 "pr" oldp)by(unfold s2,s1;slot Sep).
rewrite(YaQW _ _ _ _ _ _ P2(YaQY s2(reg f) (literal 3632069959)_ _(YaQU _ _ _)eq_refl(Lo _)ltac:(vm_compute;reflexivity))).
change(YaPz n*3632069959)with(YaQ0 n).
set(s3:=YY0 "pr" (YaQ0 n)s2).
assert(D3:YqW s3 "dg" (YDx n))by(unfold s3,s2,s1;slot Sep).
assert(S3:YqW s3 "col2" old2)by(unfold s3,s2,s1;slot Sep).
rewrite(YaQW _ _ _ _ _ _ S3(sum_value s3(reg "dg")_ _ _ D3(YaQZ s3(reg "pr")_(YaQU _ _ _)Pfit) (Lo _) (Lo _))).
set(s4:=YY0 "col2" (YDx n+YDx(YaQ0 n))s3).
assert(N4:YqW s4 "col" n)by(unfold s4,s3,s2,s1;slot Sep).
assert(H4:YqW s4 "H" h)by(unfold s4,s3,s2,s1;slot Sep).
assert(C4:YqW s4 "c" carry)by(unfold s4,s3,s2,s1;slot Sep).
assert(P4:YqW s4 "pr" (YaQ0 n))by(unfold s4,s3;slot Sep).
rewrite(YaQW _ _ _ _ _ _ C4(YaQc s4 _(reg "H")_ _ _ h _ _(high_value s4(reg "col")_ N4 Fits)H4(high_value s4(reg "col2")_(YaQU _ _ _)Sfit) (high_value s4(reg "pr")_ P4 Pfit)));reflexivity.
Qed.
Definition YaQj {F} (s:state 64 F)key l h carry:=YY0 "c" (YaQ5 l h carry) (YY0 key(YDx(l+carry))s).
Theorem YaQk {F} (s:state 64 F)k l h carry old tail:
(8<=k<15)%nat ->l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->YqW s "col" (l+carry) ->YqW s "H" h ->YqW s "c" carry ->YqW s(YH7 outputs(k-8))old ->evaluate(List.fold_right(@Seq 64)tail(YaPv k),s)=evaluate(tail,YaQj s(YH7 outputs(k-8))l h carry).
Proof.
intros K L H C Col HH CC Old;pose proof(YaQh k K)as Sep.
set(out:=YH7 outputs(k-8))in*;destruct(YaQA l h carry L H C)as(Fits&_).
cbn[YaPv List.fold_right];fold out.
rewrite(YaQW _ _ _ _ _ _ Old(YaQZ s(reg "col")_ Col Fits)).
set(u:=YY0 out(YDx(l+carry))s).
assert(Cu:YqW u "c" carry)by(unfold u;slot Sep).
assert(Nu:YqW u "col" (l+carry))by(unfold u;slot Sep).
assert(Hu:YqW u "H" h)by(unfold u;slot Sep).
assert(Div:YZD(l+carry)<base32*base32)by(apply N.div_lt_upper_bound;[discriminate|unfold base32 in*;lia]).
rewrite(YaQW _ _ _ _ _ _ Cu(sum_value u _(reg "H")_ _(high_value u(reg "col")_ Nu Fits)Hu Div ltac:(unfold base32 in*;lia)));reflexivity.
Qed.
Definition YaQl {F} (s:state 64 F):=YY0 "H" 0(YY0 "L" 0 s).
Lemma YaQm {F} (s:state 64 F)l h tail:YqW s "L" l ->YqW s "H" h ->evaluate(List.fold_right(@Seq 64)tail[assign "L" (literal 0);assign "H" (literal 0)],s)=evaluate(tail,YaQl s).
Proof.
intros L H;cbn[List.fold_right];rewrite(YaQW _ _(literal 0)_ 0 _ L eq_refl).
assert(U:YqW(YY0 "L" 0 s) "H" h)by(apply YaQV;[discriminate|exact H]).
rewrite(YaQW _ _(literal 0)_ 0 _ U eq_refl);reflexivity.
Qed.
End Qa2A.
Module Qa2B.
Import Base.
Import Qa24 Qa25.
Open Scope N_scope.
Definition Yve(ds:list N):=List.fold_right(fun d n=>d+base32*n)0 ds.
Definition YaQn(col:nat) (eligible:nat->nat->bool) (term:nat->nat->N):=List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col&&Nat.ltb j 8&&eligible i j)%bool then[term i j]else[]) (List.seq 0 8).
Definition YaQo(a b m:list N) (col:nat) :=YaQn col(fun _ _=>true) (fun i j=>List.nth i a 0*List.nth j b 0) ++YaQn col(fun _ j=>negb(Nat.eqb j 0)) (fun i j=>List.nth i m 0*List.nth j YaPp 0).
Definition YaQp a b m col:=List.fold_right N.add 0(YaQo a b m col) +
(if Nat.ltb col 8 then List.nth col m 0*3632069959 else 0).
Lemma YaQq a b m:List.length a=8%nat ->List.length b=8%nat ->List.length m=8%nat ->Yve(List.map(YaQp a b m) (List.seq 0 15))=Yve a*Yve b+Yve m*Yhs.
Proof.
intros A B M.
Ltac eight ds len:=do 8(let d:=fresh "digit" in destruct ds as[|d ds];[discriminate len|]);destruct ds;[|discriminate len];clear len.
eight a A;eight b B;eight m M.
cbv[Yve YaQp YaQo YaQn Yhs YaPp List.map List.nth List.seq List.flat_map List.fold_right List.app Nat.sub Nat.ltb Nat.leb Nat.eqb negb andb].
ring.
Qed.
 
Inductive carry_trace:list N ->list N ->N ->N ->Prop:=
|trace_done c:carry_trace[] []c c|trace_digit col digit cols digits c next final:col+c=digit+base32*next ->carry_trace cols digits next final ->carry_trace(col::cols) (digit::digits)c final.
Lemma YaQr cols ds c final:carry_trace cols ds c final ->Yve cols+c=Yve ds+base32^(N.of_nat(List.length ds))*final.
Proof.
intro H;induction H.
- cbn[Yve List.fold_right List.length N.of_nat N.pow];lia.
- change(col+base32*Yve cols+c=digit+base32*Yve digits+base32^N.of_nat(S(List.length digits))*final).
rewrite Nat2N.inj_succ,N.pow_succ_r';nia.
Qed.
Lemma YaQs a b m outputs final:List.length a=8%nat ->List.length b=8%nat ->List.length m=8%nat ->List.length outputs=7%nat ->carry_trace(List.map(YaQp a b m) (List.seq 0 15)) (List.repeat 0 8++outputs)0 final ->Yve a*Yve b+Yve m*Yhs=(base32^8)*(Yve outputs+base32^7*final).
Proof.
intros A B M U T;pose proof(YaQr _ _ _ _ T)as H.
rewrite(YaQq _ _ _ A B M),N.add_0_r,List.length_app,U in H.
change(Yve a*Yve b+Yve m*Yhs=0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*Yve outputs)))))))+base32^15*final)in H.
rewrite H;change(base32^15)with 3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176. change(base32^8)with 115792089237316195423570985008687907853269984665640564039457584007913129639936. change(base32^7)with 26959946667150639794667015087019630673637144422540572481103610249216. change base32 with 4294967296;ring.
Qed.
Definition YaQt a b m k carry:=let '(l,h):=column_parts(YaQo a b m k)in
if Nat.ltb k 8 then(YaPz(l+carry),0,YaQ4 l h carry)else(0,YDx(l+carry),YaQ5 l h carry).
Lemma YaQu a b m k carry f d next:YaQt a b m k carry=(f,d,next) ->
(Nat.ltb k 8=true ->List.nth k m 0=f) ->YaQp a b m k+carry=d+base32*next.
Proof.
unfold YaQt,YaQp;pose proof(YaQ8(YaQo a b m k))as Parts;destruct(column_parts _)as[l h];rewrite Parts.
destruct(Nat.ltb k 8)eqn:K;intros[= <- <- <-]Factor.
- rewrite(Factor eq_refl);pose proof(YaQ6 l h carry);unfold YaQ0 in H;lia.
- rewrite N.add_0_r;apply YaQ7.
Qed.
Definition YBn:=base32^8.
Definition YaQv x:=if x<? Yhs then x else x-Yhs.
Theorem YaQw a b m u:a<Yhs ->b<Yhs ->m<YBn ->a*b+m*Yhs=YBn*u ->YaQv u<Yhs/\
(YBn*YaQv u)mod Yhs=(a*b)mod Yhs.
Proof.
intros A B M Eq.
assert(P:Yhs<YBn)by(vm_compute;reflexivity).
assert(U:u<2*Yhs).
{ assert(a*b<Yhs*Yhs)by(apply N.mul_lt_mono;assumption).
assert(m*Yhs<YBn*Yhs)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert(Yhs*Yhs<=YBn*Yhs)by(apply N.mul_le_mono_r;lia).
nia. }
pose proof(f_equal(fun n=>n mod Yhs)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
unfold YaQv;destruct(N.ltb_spec u Yhs)as[Lt|Ge];[auto|].
split;[lia|];replace(YBn*u)with(YBn*(u-Yhs)+YBn*Yhs)in Cong by nia.
rewrite N.Div0.mod_add in Cong;auto.
Qed.
End Qa2B.
Module Qa2C.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A.
Definition YaQx:=["pr";"L";"H"].
Definition YaQy {F} (s u:state 64 F):=forall name n,~List.In name YaQx ->YqW s name n ->YqW u name n.
Definition YaQz {F} (s:state 64 F) (e:exp 64)n:=forall u,YaQy s u ->eval u e=Some(ValWord(n2w n)).
Lemma YaR0 {F} (s:state 64 F)name n:~List.In name YaQx ->YqW s name n ->YaQz s(reg name)n.
Proof. intros Sep V u P;apply(P name n Sep V). Qed.
Lemma YaR1 {F} (s:state 64 F)p l h:YaQy s(YaQa s p l h).
Proof. intros name n Sep V;unfold YaQa;do 3(apply YaQV;[intro Eq;apply Sep;injection Eq as<-;unfold YaQx;cbn[List.In];tauto|]);exact V. Qed.
Definition YaR2 {F} (s:state 64 F) (xy:exp 64*exp 64)p:=exists a b,p=a*b/\ a<base32/\ b<base32/\ YaQz s(fst xy)a/\ YaQz s(snd xy)b.
Definition YaR3(terms:list(exp 64*exp 64)):=List.flat_map(fun xy=>YaPr(fst xy) (snd xy))terms.
Lemma YaR4 {F} (s u:state 64 F)terms ps:YaQy s u ->List.Forall2(YaR2 s)terms ps ->List.Forall2(YaR2 u)terms ps.
Proof.
intros P H;induction H as[|xy p terms ps(a&b& -> &A&B&X&Y)R IH];constructor;[|exact IH].
exists a,b;repeat split;try assumption.
all:intros t T;first[apply X|apply Y];intros k n Sep V;apply T;[exact Sep|apply P;assumption].
Qed.
Theorem YaR5 {F} (s:state 64 F)terms ps l h old:List.Forall2(YaR2 s)terms ps ->l+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->h+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->YqW s "L" l ->YqW s "H" h ->YqW s "pr" old ->let '(dl,dh):=column_parts ps in exists u pr,YqW u "L" (l+dl) /\ YqW u "H" (h+dh) /\ YqW u "pr" pr/\
YaQy s u/\ forall tail,evaluate(List.fold_right(@Seq 64)tail(YaR3 terms),s)=evaluate(tail,u).
Proof.
revert s ps l h old;induction terms as[|[x y]terms IH];intros s ps l h old H Lcap Hcap Lv Hv Pv.
- inversion H;subst;cbn[column_parts];rewrite !N.add_0_r;exists s,old;repeat split;try assumption;try reflexivity;intros k n Sep;auto.
- inversion H as[|xy p ts rest Match M];subst.
destruct Match as(a&b& -> &A&B&X&Y).
cbn[fst snd]in X,Y.
cbn[List.length]in Lcap,Hcap;rewrite Nat2N.inj_succ in Lcap,Hcap.
assert(Fits:a*b<base32*base32)by(apply N.mul_lt_mono;assumption).
assert(LB:YDx(a*b)<base32)by apply YaQ2.
assert(HB:YZD(a*b)<base32)by(apply N.div_lt_upper_bound;[discriminate|exact Fits]).
set(u:=YaQa s(a*b)l h);assert(P:YaQy s u)by apply YaR1.
assert(PL:YqW u "L" (l+YDx(a*b)))by(unfold u,YaQa;apply YaQV;[discriminate|apply YaQU]).
assert(PH:YqW u "H" (h+YZD(a*b)))by apply YaQU.
assert(PP:YqW u "pr" (a*b))by(unfold u,YaQa;do 2(apply YaQV;[discriminate|]);apply YaQU).
pose proof(IH u rest(l+YDx(a*b)) (h+YZD(a*b)) (a*b) (YaR4 s u terms rest P M)ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia)PL PH PP)as Tail.
cbn[column_parts];destruct(column_parts rest)as[dl dh];destruct Tail as(z&pr&ZL&ZH&ZP&Keep&Run).
exists z,pr;rewrite !N.add_assoc;repeat split;try assumption.
+intros key n Sep V;apply Keep;[exact Sep|apply P;assumption].
+intro tail;unfold YaR3;cbn[List.flat_map fst snd];rewrite List.fold_right_app.
rewrite(@YaQb F s x y a b old l h _(X s ltac:(intros k n Sep V;exact V)) (Y s ltac:(intros k n Sep V;exact V))A B ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia)Pv Lv Hv).
apply Run.
Qed.
End Qa2C.
Module Qa2D.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A Qa2B Qa2C.
Definition YaR6 col(eligible:nat->nat->bool):=List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col&&Nat.ltb j 8&&eligible i j)%bool then[(i,j)]else[]) (List.seq 0 8).
Definition YaR7 col:=List.map(fun ij=>let '(i,j):=ij in(reg(YH7 input_a i),reg(YH7 input_b j))) (YaR6 col(fun _ _=>true)) ++List.map(fun ij=>let '(i,j):=ij in(reg(YH7 factors i),literal(List.nth j YaPp 0))) (YaR6 col(fun _ j=>negb(Nat.eqb j 0))).
Lemma YaR8 k: (k<15)%nat ->YaPs k++YaPt k=YaR3(YaR7 k).
Proof. intros K;do 15(destruct k as[|k];[reflexivity|]);lia. Qed.
Lemma YaR9 k eligible term:YaQn k eligible term=List.map(fun ij=>term(fst ij) (snd ij)) (YaR6 k eligible).
Proof.
unfold YaQn,YaR6;generalize(List.seq 0 8);intros ids;induction ids as[|i ids IH];[reflexivity|].
cbn[List.flat_map];rewrite IH;destruct(_&&_)%bool;reflexivity.
Qed.
Lemma YaRA k eligible i j:List.In(i,j) (YaR6 k eligible) -> (i<8/\ j<8/\ i+j=k)%nat/\ eligible i j=true.
Proof.
unfold YaR6;intros I;apply List.in_flat_map in I as(x&X&In);apply List.in_seq in X;cbn beta zeta in In.
destruct(Nat.leb x k&&Nat.ltb(k-x)8&&eligible x(k-x)%nat)%bool eqn:G;[|contradiction].
destruct In as[Eq|[]];injection Eq as<- <-;apply Bool.andb_true_iff in G as[G H];apply Bool.andb_true_iff in G as[G J].
apply Nat.leb_le in G;apply Nat.ltb_lt in J;split;[lia|exact H].
Qed.
Definition YaRB {F} (s:state 64 F)keys digits used:=forall i,(i<used)%nat ->YqW s(YH7 keys i) (List.nth i digits 0) /\ List.nth i digits 0<base32.
Lemma YaRC k: (k<8)%nat -> ~List.In(YH7 input_a k)YaQx/\
~List.In(YH7 input_b k)YaQx/\ ~List.In(YH7 factors k)YaQx.
Proof.
intro K;do 8(destruct k as[|k];[vm_compute;intuition discriminate|]);lia.
Qed.
Lemma YaRD {A B C:Type} (xs:list A) (f:A->B) (g:A->C) (rel:B->C->Prop):
(forall x,List.In x xs ->rel(f x) (g x)) ->List.Forall2 rel(List.map f xs) (List.map g xs).
Proof.
induction xs;intros P;constructor;[apply P;left;reflexivity|apply IHxs;intros x X;apply P;right;exact X].
Qed.
Lemma YaRE {F} (s:state 64 F)k a b m:YaRB s input_a a 8 ->YaRB s input_b b 8 ->YaRB s factors m(Nat.min k 8) ->List.Forall2(YaR2 s) (YaR7 k) (YaQo a b m k).
Proof.
intros A B M;unfold YaR7,YaQo;rewrite !YaR9;apply List.Forall2_app;apply YaRD;intros[i j]I;destruct(YaRA _ _ _ _ I)as[(Li&Lj&Sum)E];cbn[fst snd].
- destruct(A i Li)as[Ai As];destruct(B j Lj)as[Bj Bs];exists(List.nth i a 0),(List.nth j b 0);repeat split;try assumption.
+apply YaR0;[exact(proj1(YaRC i Li))|exact Ai].
+apply YaR0;[exact(proj1(proj2(YaRC j Lj)))|exact Bj].
- apply Bool.negb_true_iff,Nat.eqb_neq in E;destruct(M i ltac:(lia))as[Mi Ms].
assert(P:List.nth j YaPp 0<base32)by(do 8(destruct j as[|j];[vm_compute;reflexivity|]);lia).
exists(List.nth i m 0),(List.nth j YaPp 0);repeat split;try assumption.
+apply YaR0;[exact(proj2(proj2(YaRC i Li)))|exact Mi].
Qed.
Lemma YaRF a b m k: (k<15)%nat -> (List.length(YaQo a b m k)<=15)%nat.
Proof.
intros K;unfold YaQo;rewrite !YaR9,List.length_app,!List.length_map.
do 15(destruct k as[|k];[vm_compute;lia|]);lia.
Qed.
Theorem YaRG {F} (s:state 64 F)k a b m old:
(k<15)%nat ->YaRB s input_a a 8 ->YaRB s input_b b 8 ->YaRB s factors m(Nat.min k 8) ->YqW s "L" 0 ->YqW s "H" 0 ->YqW s "pr" old ->let '(l,h):=column_parts(YaQo a b m k)in exists u pr,YqW u "L" l/\ YqW u "H" h/\ YqW u "pr" pr/\ YaQy s u/\
forall tail,evaluate(List.fold_right(@Seq 64)tail(YaPs k++YaPt k),s)=evaluate(tail,u).
Proof.
intros K A B M L H P;rewrite(YaR8 k K).
pose proof(YaRF a b m k K)as Size.
assert(Fits:0+N.of_nat(List.length(YaQo a b m k))*(base32-1)<base32*base32)by(unfold base32;lia).
exact(YaR5 s _ _ 0 0 old(YaRE s k a b m A B M)Fits Fits L H P).
Qed.
End Qa2D.
Module Qa2E.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A Qa2B Qa2C Qa2D.
Definition YaRH k:=if Nat.ltb k 8 then YH7 factors k else YH7 outputs(k-8).
Definition YaRI:=YaQe++factors++outputs.
Definition ready {F} (s:state 64 F):=forall key,List.In key YaRI ->exists n,YqW s key n.
Lemma YaRJ {F} (s:state 64 F)k n:ready s ->ready(YY0 k n s).
Proof.
intros R key I;destruct(decide(strlit k=strlit key))as[Eq|Sep].
- injection Eq as ->;exists n;apply YaQU.
- destruct(R _ I)as[v V];exists v;apply YaQV;assumption.
Qed.
Lemma YaRK {F} (s u:state 64 F)l h pr:ready s ->YaQy s u ->YqW u "L" l ->YqW u "H" h ->YqW u "pr" pr ->ready u.
Proof.
intros R P L H Pr k I;destruct(in_dec(fun a b:string=>decide(a=b))k YaQx)as[T|T].
- destruct T as[<-|[<-|[<-|[]]]];eauto.
- destruct(R k I)as[v V];exists v;exact(P k v T V).
Qed.
Lemma YaRL k: (k<15)%nat ->List.In(YaRH k)YaRI.
Proof. intros K;do 15(destruct k as[|k];[unfold YaRH,YaRI,YaQe,outputs,factors,YH7;cbn;tauto|]);lia. Qed.
Definition YaRM {F} (s u:state 64 F)k:=forall name n,
~List.In name YaQe ->strlit(YaRH k)<>strlit name ->YqW s name n ->YqW u name n.
Lemma YaRN {F} (s:state 64 F)ts ps:List.Forall2(YaR2 s)ts ps ->List.Forall(fun p=>p<base32*base32)ps.
Proof. intros R;induction R as[|xy p ts ps(a&b& -> &A&B&_)R IH];constructor;[apply N.mul_lt_mono;assumption|exact IH]. Qed.
Definition YaRO {F} (s u:state 64 F) (ops:list(prog 64)):=forall tail,evaluate(List.fold_right(@Seq 64)tail ops,s)=evaluate(tail,u).
Definition YaRP {F} (s u:state 64 F)k digit carry:=ready u/\ YqW u "L" 0/\ YqW u "H" 0/\ YqW u "c" carry/\
YqW u(YaRH k)digit/\ YaRM s u k.
Ltac declared:=unfold YaRI,YaQe;cbn[List.app List.In];tauto.
Ltac preserve_named Nkey:=repeat first[assumption|apply YaQV;[first[assumption|let E:=fresh in intro E;injection E as<-;apply Nkey;unfold YaQe;cbn[List.In];tauto]|]].
Lemma YaRQ {F} (s:state 64 F)k l h carry:
(k<15)%nat ->l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->ready s ->YqW s "L" l ->YqW s "H" h ->YqW s "c" carry ->let low:=Nat.ltb k 8 in let digit:=if low then YaPz(l+carry)else YDx(l+carry)in
let next:=if low then YaQ4 l h carry else YaQ5 l h carry in
exists u,YaRP s u k digit next/\
YaRO s u([assign "col" (Op Add[reg "L";reg "c"])]++
(if low then YaPu k else YaPv k)++[assign "L" (literal 0);assign "H" (literal 0)]).
Proof.
intros K L H C R Lv Hv Cv low digit next.
destruct(R "col" ltac:(declared))as[old Old].
set(mid:=YY0 "col" (l+carry)s).
assert(MC:YqW mid "col" (l+carry))by apply YaQU.
assert(MH:YqW mid "H" h)by(apply YaQV;[discriminate|exact Hv]).
assert(Mcarry:YqW mid "c" carry)by(apply YaQV;[discriminate|exact Cv]).
assert(Rm:ready mid)by(apply YaRJ,R).
destruct(Rm(YaRH k) (YaRL _ K))as[o O].
unfold YaRH in O;unfold digit,next,low;destruct(Nat.ltb_spec k 8)as[Below|Above].
- assert(Case:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia).
set(f:=YH7 factors k)in*;pose proof(YaQg k Below)as Sep;fold f in Sep.
destruct(Rm "pr" ltac:(declared))as[pr Pr];destruct(Rm "dg" ltac:(declared))as[dg Dg];destruct(Rm "col2" ltac:(declared))as[n2 S2].
set(z:=YaQd mid f l h carry);exists(YaQl z).
assert(ZL:YqW z "L" l)by(unfold z,YaQd,mid;slot Sep).
assert(ZH:YqW z "H" h)by(unfold z,YaQd,mid;slot Sep).
split.
+unfold YaRP,YaRH;rewrite Case;fold f;split;[unfold YaQl,z,YaQd;repeat apply YaRJ;exact R|].
repeat split;try solve[unfold YaQl,z,YaQd;slot Sep].
intros name n Nkey Diff V;unfold YaRH in Diff;rewrite Case in Diff;fold f in Diff;unfold YaQl,z,YaQd,mid;preserve_named Nkey.
+intro tail;cbn[List.app List.fold_right];rewrite(YaQW _ _ _ _ _ _ Old(sum_value s(reg "L") (reg "c")_ _ Lv Cv ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia))).
fold mid;rewrite List.fold_right_app,(YaQi mid k l h carry o pr dg n2 _ Below L H C MC MH Mcarry Pr Dg S2 O).
exact(YaQm z l h tail ZL ZH).
- assert(Case:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia).
set(f:=YH7 outputs(k-8))in*;pose proof(YaQh k ltac:(lia))as Sep;fold f in Sep.
set(z:=YaQj mid f l h carry);exists(YaQl z).
assert(ZL:YqW z "L" l)by(unfold z,YaQj,mid;slot Sep).
assert(ZH:YqW z "H" h)by(unfold z,YaQj,mid;slot Sep).
split.
+unfold YaRP,YaRH;rewrite Case;fold f;split;[unfold YaQl,z,YaQj;repeat apply YaRJ;exact R|].
repeat split;try solve[unfold YaQl,z,YaQj;slot Sep].
intros name n Nkey Diff V;unfold YaRH in Diff;rewrite Case in Diff;fold f in Diff;unfold YaQl,z,YaQj,mid;preserve_named Nkey.
+intro tail;cbn[List.app List.fold_right];rewrite(YaQW _ _ _ _ _ _ Old(sum_value s(reg "L") (reg "c")_ _ Lv Cv ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia))).
fold mid;rewrite List.fold_right_app,(YaQk mid k l h carry o _ ltac:(lia)L H C MC MH Mcarry O).
exact(YaQm z l h tail ZL ZH).
Qed.
Lemma YaRR name:~List.In name YaQe -> ~List.In name YaQx.
Proof. unfold YaQe,YaQx;cbn[List.In];tauto. Qed.
Theorem YaRS {F} (s:state 64 F)k a b m carry:
(k<15)%nat ->YaRB s input_a a 8 ->YaRB s input_b b 8 ->YaRB s factors m(Nat.min k 8) ->ready s ->YqW s "L" 0 ->YqW s "H" 0 ->YqW s "c" carry ->carry<32*base32 ->let '(f,d,next):=YaQt a b m k carry in exists t,YaRP s t k(if Nat.ltb k 8 then f else d)next/\ next<32*base32/\
(if Nat.ltb k 8 then f else d)<base32/\ YaRO s t(YaPw k).
Proof.
intros K A B M R Lv Hv C Small;destruct(R "pr" ltac:(declared))as[old Old].
pose proof(YaRG s k a b m old K A B M Lv Hv Old)as Row.
pose proof(YaQ9 _(YaRN s _ _(YaRE s k a b m A B M)))as Bounds.
unfold YaQt;destruct(column_parts _)as[l h].
destruct Row as(u&pr&UL&UH&UP&Keep&Run);destruct Bounds as[L H].
pose proof(YaRF a b m k K)as Size.
assert(Lmax:l<=15*(base32-1))by(unfold base32 in*;lia).
assert(Hmax:h<=15*(base32-1))by(unfold base32 in*;lia).
assert(Cu:YqW u "c" carry)by(apply Keep;[unfold YaQx;cbn[List.In];intuition discriminate|exact C]).
destruct(YaRQ u k l h carry K Lmax Hmax Small(YaRK s u l h pr R Keep UL UH UP)UL UH Cu)as(t&Exit&End).
destruct Exit as(Ready&Lt&Ht&Ct&Digit&Frame).
destruct(YaQA l h carry Lmax Hmax Small)as(_&_&_&Lo&Hi).
assert(Both:YaRO s t(YaPw k)).
{ intro tail;unfold YaPw;rewrite List.fold_right_app,List.fold_right_app.
pose proof(Run(List.fold_right(@Seq 64)tail([assign "col" (Op Add[reg "L";reg "c"])]++(if Nat.ltb k 8 then YaPu k else YaPv k)++[assign "L" (literal 0);assign "H" (literal 0)])))as Start.
rewrite List.fold_right_app in Start;rewrite Start;apply End. }
assert(Protect:YaRM s t k)by(intros key n X Y V;apply Frame;[exact X|exact Y|apply Keep;[apply YaRR,X|exact V]]).
destruct(Nat.ltb k 8);exists t;unfold YaRP;repeat split;try assumption;apply YaQ2.
Qed.
End Qa2E.
Module Qa2F.
Import Base.
Import Qa24 Qa25 Qa2B.
Open Scope N_scope.
Fixpoint lower_columns a b(k count:nat) (prefix:list N)carry:list N*N:=match count with O=>(prefix,carry) |S more=>let '(l,h):=column_parts(YaQo a b prefix k)in
lower_columns a b(S k)more(prefix++[YaPz(l+carry)]) (YaQ4 l h carry)end.
Fixpoint upper_columns a b m(k count:nat)carry:list N*N:=match count with O=>([],carry) |S more=>let '(l,h):=column_parts(YaQo a b m k)in
let '(digits,last):=upper_columns a b m(S k)more(YaQ5 l h carry)in(YDx(l+carry)::digits,last)end.
Lemma YaRT a b prefix k more:List.length prefix=k ->YaQo a b(prefix++more)k=YaQo a b prefix k.
Proof.
intro Len;unfold YaQo;f_equal;unfold YaQn.
apply List.flat_map_ext;intros i.
destruct(Nat.leb i k&&Nat.ltb(k-i)8&&negb(Nat.eqb(k-i)0))%bool eqn:Take;[|reflexivity].
apply Bool.andb_true_iff in Take as[_ P];apply Bool.negb_true_iff,Nat.eqb_neq in P.
rewrite List.app_nth1 by lia;reflexivity.
Qed.
Lemma YaRU a b count k prefix carry m final:List.length prefix=k -> (k+count<=8)%nat ->lower_columns a b k count prefix carry=(m,final) ->exists suffix,m=prefix++suffix/\ List.length suffix=count/\ List.Forall(fun x=>x<base32)suffix/\
carry_trace(List.map(YaQp a b m) (List.seq k count)) (List.repeat 0 count)carry final.
Proof.
revert k prefix carry;induction count as[|count IH];intros k prefix carry Len Bound E.
- injection E as -> ->;exists[];rewrite List.app_nil_r;repeat split;constructor.
- cbn[lower_columns]in E;destruct(column_parts(YaQo a b prefix k))as[l h]eqn:Parts.
set(f:=YaPz(l+carry))in*.
destruct(IH(S k) (prefix++[f]) (YaQ4 l h carry)ltac:(rewrite List.length_app,Len;cbn;lia)ltac:(lia)E)as(rest&M&Size&Small&Tail).
assert(Eq:m=prefix++(f::rest))by(rewrite M,<-List.app_assoc;reflexivity).
exists(f::rest);split;[exact Eq|];split;[cbn;congruence|];split.
+constructor;[apply YaQ2|exact Small].
+cbn[List.seq List.map List.repeat];eapply trace_digit;[|exact Tail].
eapply(YaQu a b m k carry f 0(YaQ4 l h carry)).
*unfold YaQt;rewrite Eq,YaRT by exact Len;rewrite Parts.
assert(K:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia);rewrite K;reflexivity.
*intros _;rewrite Eq,List.app_nth2 by lia;replace(k-List.length prefix)%nat with O by lia;reflexivity.
Qed.
Lemma YaRV a b m count k carry ds final:
(8<=k)%nat ->upper_columns a b m k count carry=(ds,final) ->List.length ds=count/\ carry_trace(List.map(YaQp a b m) (List.seq k count))ds carry final.
Proof.
revert k carry ds final;induction count as[|count IH];intros k carry ds final Bound E.
- injection E as<- <-;split;[reflexivity|constructor].
- cbn[upper_columns]in E;destruct(column_parts(YaQo a b m k))as[l h]eqn:P.
destruct(upper_columns a b m(S k)count(YaQ5 l h carry))as[tail last]eqn:T;injection E as<- <-.
destruct(IH(S k) (YaQ5 l h carry)tail last ltac:(lia)T)as[Len Trace];split;[cbn;congruence|].
cbn[List.seq List.map];eapply trace_digit;[|exact Trace].
eapply(YaQu a b m k carry 0);assert(K:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia).
+unfold YaQt;rewrite P,K;reflexivity.
+congruence.
Qed.
Lemma YaRW a b c d x y z:carry_trace a b x y ->carry_trace c d y z ->carry_trace(a++c) (b++d)x z.
Proof. intros H;induction H;intros T;[exact T|cbn;econstructor;eauto]. Qed.
Lemma YaRX ds:List.Forall(fun x=>x<base32)ds ->Yve ds<base32^N.of_nat(List.length ds).
Proof. intros H;induction H;[reflexivity|];change(x+base32*Yve l<base32^N.of_nat(S(List.length l)));rewrite Nat2N.inj_succ,N.pow_succ_r';unfold base32 in*;lia. Qed.
Definition YaRY a b:=let '(m,c):=lower_columns a b 0 8[]0 in let '(ds,last):=upper_columns a b m 8 7 c in
YaQv(Yve ds+base32^7*last).
Theorem YaRZ a b:List.length a=8%nat ->List.length b=8%nat ->Yve a<Yhs ->Yve b<Yhs ->YaRY a b<Yhs/\
(YBn*YaRY a b)mod Yhs=(Yve a*Yve b)mod Yhs.
Proof.
intros A B Ra Rb;unfold YaRY.
destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U.
destruct(YaRU a b 8 0[]0 m c eq_refl ltac:(lia)L)as(suffix& -> &Size&Small&T).
destruct(YaRV a b([]++suffix)7 8 c ds last ltac:(lia)U)as[Len Trace].
apply(YaQw _ _(Yve suffix)_ Ra Rb).
- pose proof(YaRX _ Small)as Bound;rewrite Size in Bound;exact Bound.
- eapply(YaQs _ _ suffix _ _ A B Size Len).
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YaRW;[exact T|exact Trace].
Qed.
End Qa2F.
Module Qa2G.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A Qa2B Qa2C Qa2D Qa2E Qa2F.
Definition produced:=factors++outputs.
Definition YaRa k:=List.firstn k produced.
Definition YaRb k:=input_a++input_b++YaRa k.
Definition YaRc k:=List.forallb(fun name=>negb(existsb(fun temp=>bool_decide(name=temp))YaQe) &&negb(bool_decide(strlit(YaRH k)=strlit name))) (YaRb k).
Lemma YaRd:List.forallb YaRc(List.seq 0 15)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaRe {F} (s u:state 64 F)k digit carry name n:
(k<15)%nat ->List.In name(YaRb k) ->YaRP s u k digit carry ->YqW s name n ->YqW u name n.
Proof.
intros K I(_&_&_&_&_&Frame);apply Frame.
all:pose proof YaRd as H;apply List.forallb_forall with(x:=k)in H;[|apply List.in_seq;lia];unfold YaRc in H;apply List.forallb_forall with(x:=name)in H;[|exact I];apply Bool.andb_true_iff in H as[T D].
- intro Bad;apply Bool.negb_true_iff in T.
assert(X:existsb(fun temp=>bool_decide(name=temp))YaQe=true)by(apply List.existsb_exists;exists name;split;[exact Bad|apply bool_decide_spec;reflexivity]);congruence.
- intro Eq;apply Bool.negb_true_iff in D;apply(proj2(bool_decide_spec _))in Eq;congruence.
Qed.
Lemma name_in ks i:(i<List.length ks)%nat ->List.In(YH7 ks i)ks.
Proof. intros H;apply List.nth_In,H. Qed.
Definition YaRf {F} (s:state 64 F)a b carry:=ready s/\ YqW s "L" 0/\ YqW s "H" 0/\ YqW s "c" carry/\ carry<32*base32/\
YaRB s input_a a 8/\ YaRB s input_b b 8.
Lemma YaRg {F} (s u:state 64 F)a b k digit carry old:
(k<15)%nat ->YaRf s a b old ->YaRP s u k digit carry ->carry<32*base32 ->YaRf u a b carry.
Proof.
intros K(_&_&_&_&_&A&B)Exit Small;pose proof Exit as(R&L&H&C&D&Frame).
split;[exact R|];split;[exact L|];split;[exact H|];split;[exact C|];split;[exact Small|].
split;intros i I;[destruct(A i I)as[V S]|destruct(B i I)as[V S]];split;try assumption.
all:eapply(YaRe s u k digit carry);[exact K| |exact Exit|exact V].
- unfold YaRb;apply List.in_or_app;left;apply name_in;exact I.
- unfold YaRb;apply List.in_or_app;right;apply List.in_or_app;left;apply name_in;exact I.
Qed.
Lemma YaRh {A} (xs:list A)i k d:(i<k)%nat ->List.nth i(List.firstn k xs)d=List.nth i xs d.
Proof. revert xs i;induction k;intros xs i H;[lia|];destruct xs,i;try reflexivity;cbn;apply IHk;lia. Qed.
Lemma YaRi k i: (i<k/\ i<8)%nat ->List.In(YH7 factors i) (YaRb k).
Proof.
intros[Lt I];unfold YaRb;apply List.in_or_app;right;apply List.in_or_app;right.
unfold YaRa;replace(YH7 factors i)with(YH7(List.firstn k produced)i).
- apply name_in;rewrite List.length_firstn;change(List.length produced)with 15%nat;lia.
- unfold YH7;rewrite YaRh by lia;unfold produced;rewrite List.app_nth1 by exact I;reflexivity.
Qed.
Lemma YaRj k i: (i<k/\ k<=15)%nat ->List.In(YH7 produced i) (YaRb k).
Proof.
intros[Lt K];unfold YaRb;apply List.in_or_app;right;apply List.in_or_app;right.
unfold YaRa;replace(YH7 produced i)with(YH7(List.firstn k produced)i).
- apply name_in;rewrite List.length_firstn;change(List.length produced)with 15%nat;lia.
- unfold YH7;rewrite YaRh by lia;reflexivity.
Qed.
Definition series k n:=List.flat_map YaPw(List.seq k n).
Lemma YaRk {F} (s u t:state 64 F)k n:YaRO s u(YaPw k) ->YaRO u t(series(S k)n) ->YaRO s t(series k(S n)).
Proof. intros First Rest tail;cbn[series List.seq List.flat_map];rewrite List.fold_right_app,First;apply Rest. Qed.
Lemma YaRl {F} (s u:state 64 F)ks digits used k d c:List.length digits=used ->YaRB s ks digits used ->
(forall i,(i<used)%nat ->List.In(YH7 ks i) (YaRb k)) ->YaRH k=YH7 ks used ->YaRP s u k d c ->d<base32 -> (k<15)%nat ->YaRB u ks(digits++[d]) (S used).
Proof.
intros Len Old Names Name Exit Small K i Bound;destruct(Nat.eq_dec i used)as[->|Ne].
- rewrite List.app_nth2 by lia;replace(used-List.length digits)%nat with O by lia;cbn[List.nth].
split;[rewrite<-Name;exact(proj1(proj2(proj2(proj2(proj2 Exit)))))|exact Small].
- assert(I:(i<used)%nat)by lia;rewrite List.app_nth1 by lia;destruct(Old i I)as[V Fits];split;[eapply(YaRe s u k d c _ _ K(Names i I)Exit V)|exact Fits].
Qed.
Theorem YaRm {F} count(s:state 64 F)k a b prefix carry:
(k+count<=8)%nat ->List.length prefix=k ->YaRf s a b carry ->YaRB s factors prefix k ->let '(m,c):=lower_columns a b k count prefix carry in exists u,YaRf u a b c/\ YaRB u factors m(k+count) /\ YaRO s u(series k count).
Proof.
revert s k prefix carry;induction count as[|count IH];intros s k prefix carry Limit Len Entry Digits.
- cbn[lower_columns];rewrite Nat.add_0_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as(R&L&H&C&Small&A&B).
assert(Min:Nat.min k 8=k)by lia;pose proof(YaRS s k a b prefix carry ltac:(lia)A B ltac:(rewrite Min;exact Digits)R L H C Small)as Step.
unfold YaQt in Step;cbn[lower_columns];destruct(column_parts _)as[l h].
assert(K:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia);rewrite K in Step.
destruct Step as(u&Post&Next&Fits&Run).
pose proof(YaRg s u a b k _ _ carry ltac:(lia)Entry Post Next)as Eu.
pose proof(YaRl s u factors prefix k k _ _ Len Digits ltac:(intros;apply YaRi;lia)ltac:(unfold YaRH;rewrite K;reflexivity)Post Fits ltac:(lia))as Du.
pose proof(IH u(S k) (prefix++[YaPz(l+carry)]) (YaQ4 l h carry)ltac:(lia)ltac:(rewrite List.length_app,Len;cbn;lia)Eu Du)as Tail.
destruct(lower_columns a b(S k)count _ _)as[m last];destruct Tail as(t&Et&Dt&Rt).
exists t;split;[exact Et|];split;[replace(k+S count)%nat with(S k+count)%nat by lia;exact Dt|eapply YaRk;eassumption].
Qed.
Lemma YaRn k i: (8<=k<=15/\ i<k-8)%nat ->List.In(YH7 outputs i) (YaRb k).
Proof.
intros B;replace(YH7 outputs i)with(YH7 produced(8+i)).
- apply YaRj;lia.
- unfold YH7,produced;rewrite List.app_nth2 by(change(8<=8+i)%nat;lia).
change(List.length factors)with 8%nat;replace(8+i-8)%nat with i by lia;reflexivity.
Qed.
Theorem YaRo {F} count(s:state 64 F)k a b m past carry:
(8<=k/\ k+count<=15)%nat ->List.length past=(k-8)%nat ->YaRf s a b carry ->YaRB s factors m 8 ->YaRB s outputs past(k-8) ->let '(ds,last):=upper_columns a b m k count carry in exists u,YaRf u a b last/\ YaRB u outputs(past++ds) (k+count-8) /\ YaRO s u(series k count).
Proof.
revert s k past carry;induction count as[|count IH];intros s k past carry Limit Len Entry Factors Digits.
- cbn[upper_columns];rewrite Nat.add_0_r,List.app_nil_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as(R&L&H&C&Small&A&B).
assert(Min:Nat.min k 8=8%nat)by lia;pose proof(YaRS s k a b m carry ltac:(lia)A B ltac:(rewrite Min;exact Factors)R L H C Small)as Step.
unfold YaQt in Step;cbn[upper_columns];destruct(column_parts _)as[l h].
assert(K:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia);rewrite K in Step.
destruct Step as(u&Post&Next&Fits&Run).
pose proof(YaRg s u a b k _ _ carry ltac:(lia)Entry Post Next)as Eu.
assert(Fu:YaRB u factors m 8).
{ intros i I;destruct(Factors i I)as[V FitsM];split;[eapply(YaRe s u k _ _ _ _ ltac:(lia) (YaRi k i ltac:(lia))Post V)|exact FitsM]. }
pose proof(YaRl s u outputs past(k-8)k _ _ Len Digits ltac:(intros;apply YaRn;lia)ltac:(unfold YaRH;rewrite K;reflexivity)Post Fits ltac:(lia))as Du.
replace(S(k-8))with(S k-8)%nat in Du by lia.
pose proof(IH u(S k) (past++[YDx(l+carry)]) (YaQ5 l h carry)ltac:(lia)ltac:(rewrite List.length_app,Len;cbn;lia)Eu Fu Du)as Tail.
destruct(upper_columns a b m(S k)count _)as[ds last];destruct Tail as(t&Et&Dt&Rt).
exists t;split;[exact Et|];split;[rewrite<-List.app_assoc in Dt;replace(k+S count-8)%nat with(S k+count-8)%nat by lia;exact Dt|eapply YaRk;eassumption].
Qed.
Definition YaRp a b:=let '(m,c):=lower_columns a b 0 8[]0 in upper_columns a b m 8 7 c.
End Qa2G.
Module Qa2H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f.
Lemma YaRq a b ds last:List.length a=8%nat ->List.length b=8%nat ->Yve a<Yhs ->Yve b<Yhs ->YaRp a b=(ds,last) ->List.length ds=7%nat/\ last<base32/\ Yve ds+base32^7*last<2*Yhs.
Proof.
intros A B Va Vb;unfold YaRp;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YaRU a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms& -> &Len&Small&T).
destruct(YaRV a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:Yve a*Yve b+Yve ms*Yhs=YBn*(Yve ds+base32^7*last)).
{ apply YaQs;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YaRW;[exact T|exact High]. }
pose proof(YaRX _ Small)as M;rewrite Len in M;change(Yve ms<YBn)in M.
assert(P:2*Yhs<YBn)by(vm_compute;reflexivity).
assert(Ubound:Yve ds+base32^7*last<2*Yhs).
{ assert(Yve a*Yve b<Yhs*Yhs)by(apply N.mul_lt_mono;assumption).
assert(Yve ms*Yhs<YBn*Yhs)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert(Yhs*Yhs<=YBn*Yhs)by(apply N.mul_le_mono_r;lia).
nia. }
split;[exact Out|split;[|exact Ubound]].
change YBn with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
Qed.
Definition YaRr l h:=Op Or[reg l;panLang.Shift ast.Lsl(reg h) (literal 32)]:exp 64.
Definition YaRs l h:=l+h*base32.
Lemma YaRt {F} (s:state 64 F)low high a b:YqW s low a ->YqW s high b ->a<base32 ->b<base32 ->eval s(YaRr low high)=Some(ValWord(n2w(YaRs a b))).
Proof.
intros A B L H;cbn[YaRr eval reg literal extra.OPT_MMAP];unfold YqW,Ya in A,B;rewrite A,B.
change(Some(ValWord(word_or(n2w a:word 64) (word_or(word_lsl(n2w b)32) (n2w 0))))=Some(ValWord(n2w(YaRs a b)))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _))))),pack_words by(unfold base32 in*;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Definition YaRu:=panLang.RStruct[YaRr "u0" "u1";YaRr "u2" "u3";YaRr "u4" "u5";YaRr "u6" "c"].
Lemma YaRv a b:a<base32 ->b<base32 ->w2n(n2w(YaRs a b):word 64)=YaRs a b.
Proof. intros;apply YaQX;unfold YaRs,base32 in*;lia. Qed.
Theorem YaRw {F} (s:state 64 F)ds last:List.length ds=7%nat ->last<base32 ->YaRB s outputs ds 7 ->YqW s "c" last ->exists v,eval s YaRu=Some v/\ number v(Yve ds+base32^7*last).
Proof.
intros Len Carry Live C.
do 7(let d:=fresh "d" in destruct ds as[|d ds];[discriminate Len|]);destruct ds;[|discriminate Len].
do 1(destruct(Live 0%nat ltac:(lia))as[R0 L0];destruct(Live 1%nat ltac:(lia))as[R1 L1];destruct(Live 2%nat ltac:(lia))as[R2 L2];destruct(Live 3%nat ltac:(lia))as[R3 L3];destruct(Live 4%nat ltac:(lia))as[R4 L4];destruct(Live 5%nat ltac:(lia))as[R5 L5];destruct(Live 6%nat ltac:(lia))as[R6 L6]).
cbn[YH7 outputs List.nth]in R0,R1,R2,R3,R4,R5,R6,L0,L1,L2,L3,L4,L5,L6.
pose proof(YaRt _ _ _ _ _ R0 R1 L0 L1)as E0;pose proof(YaRt _ _ _ _ _ R2 R3 L2 L3)as E1;pose proof(YaRt _ _ _ _ _ R4 R5 L4 L5)as E2;pose proof(YaRt _ _ _ _ _ R6 C L6 Carry)as E3.
unfold YaRu;cbn[eval extra.OPT_MMAP];rewrite E0,E1,E2,E3;eexists;split;[reflexivity|].
unfold number;do 4 eexists;split;[reflexivity|];cbn[limbs_value Yve List.fold_right];rewrite !YaRv by assumption.
unfold YaRs;change base32 with 4294967296;change(4294967296^7)with 26959946667150639794667015087019630673637144422540572481103610249216;ring.
Qed.
End Qa2H.
Module Qa2I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa1d Qa1c.
Import backend_common.
Definition YaRx a b:=if a<?b then YT7+a-b else a-b.
Lemma YaRy {F} : @pair_contract F(strlit "u256_sub") (fun a b ret=>number ret(YaRx a b)).
Proof.
eapply YaP4 with(p:=Yi guestFn_u256_sub)(sh:=Yg7);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct(YaLi s t a b c d e f g h ret A B E)as(rs&k&Chain&Out).
destruct(YaMR _ _ _ E)as(i&j&l&z&R).
rewrite R in Out;assert(rs=[i;j;l;z])as ->by(apply YaP5;symmetry;exact Out).
exists i,j,l,z;split;[exact R|].
destruct(YaLZ _ _ _ _ _ Chain ltac:(reflexivity))as(K&Sz&Sum).
change(limb_modulus[a;b;c;d])with YT7 in Sum.
change(w2n(n2w 1:word 64))with 1 in Sum.
pose proof(YaLY[i;j;l;z])as Bound;change(limb_modulus[i;j;l;z])with YT7 in Bound.
unfold YaRx;destruct(N.ltb_spec(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));destruct(N.eq_dec(w2n k)0)as[Zero|Non];[rewrite Zero,N.mul_0_r in Sum;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Sum;lia|rewrite Zero,N.mul_0_r in Sum;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Sum;lia].
Qed.
Lemma YaRz {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3:Yir s(strlit "a") [a0;a1;a2;a3] ->Yir s(strlit "b") [b0;b1;b2;b3] ->exists(r0 r1 r2 r3 k:word 64),fst(evaluate(Yi guestFn_u256_add,s))=Some(panSem.Return(quad r0 r1 r2 r3)) /\
limbs_value[a0;a1;a2;a3]+limbs_value[b0;b1;b2;b3]=limbs_value[r0;r1;r2;r3]+YT7*w2n k.
Proof.
unfold Yir;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;split.
2:{ destruct(YaQJ a0 b0(n2w 0)r0 k0 ltac:(change(0<=1);lia)L0)as[C0 B0];destruct(YaQJ _ _ _ _ _ C0 L1)as[C1 B1];destruct(YaQJ _ _ _ _ _ C1 L2)as[C2 B2];destruct(YaQJ _ _ _ _ _ C2 L3)as[C3 B3];change(w2n(n2w 0:word 64))with 0 in B0;cbn[limbs_value];unfold radix in*;change YT7 with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia. }
cbn[Yi guestFn_u256_add body];fold YaLc.
erewrite(YaM3 _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|Yle|Yle|Yle|exact L0].
erewrite(YaM3 _ _ _ _ _ _ a1 b1 k0 r1 k1);[|Yle|Yle|Yle|exact L1].
erewrite(YaM3 _ _ _ _ _ _ a2 b2 k1 r2 k2);[|Yle|Yle|Yle|exact L2].
erewrite(YaM3 _ _ _ _ _ _ a3 b3 k2 r3 k3);[|Yle|Yle|Yle|exact L3].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP YaLd set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaS0 {F} : @pair_contract F(strlit "u256_add") (fun a b ret=>number ret((a+b)mod YT7)).
Proof.
eapply YaP4 with(p:=Yi guestFn_u256_add)(sh:=Yg7);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct(YaRz s _ _ _ _ _ _ _ _ A B)as(i&j&l&z&k&R&Sum);rewrite E in R;injection R as ->.
exists i,j,l,z;split;[reflexivity|rewrite Sum,(N.mul_comm YT7),N.Div0.mod_add,N.mod_small;[reflexivity|exact(YaLY[i;j;l;z])]].
Qed.
End Qa2I.
Module Qa2J.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e.
Definition YaS1 x m:=N.div2(if N.even x then x else x+m).
Lemma YaS2 a b c d k:w2n k<=1 ->limbs_value[YSj a b;YSj b c;YSj c d;YSj d k]=N.div2(limbs_value[a;b;c;d]+YT7*w2n k).
Proof.
intro K;pose proof(YaLP[a;b;c;d;k])as V.
assert(Z:w2n(word_lsr k 1)=0)by(rewrite w2n_lsr;apply N.div_small;change(w2n k<2);lia).
replace(limbs_value[a;b;c;d]+YT7*w2n k)with(limbs_value[a;b;c;d;k])by(cbn[limbs_value];unfold YT7;change(2^256)with 115792089237316195423570985008687907853269984665640564039457584007913129639936;ring).
rewrite<-V;cbn[half_limbs limbs_value];rewrite Z;ring.
Qed.
Lemma YaS3 {F} (s t:state 64 F)a b c d e f g h v:code s=Yh ->Yir s(strlit "x") [a;b;c;d] ->Yir s(strlit "m") [e;f;g;h] ->evaluate(YaMA,s)=(Some(panSem.Return v),t) ->number v(N.div2(limbs_value[a;b;c;d]+limbs_value[e;f;g;h])).
Proof.
intros C X M E;unfold YaMA in E;cbn[Yi guestFn_mod_half body]in E.
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&ret&u&last&Args&L&Run&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;change(FLOOKUP(locals s)(strlit "x")=Some(quad a b c d))in X;change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in M;rewrite X,M in Args;injection Args as<-;change(lookup_code(code s) (strlit "u256_add_carry") [quad a b c d;quad e f g h]=Some(p,(ls,sh)))in L.
rewrite C,(YaM6(strlit "u256_add_carry") (strlit "a") (strlit "b") (Yi guestFn_u256_add_carry)YaM5 a b c d e f g h ltac:(discriminate)YaMB)in L;injection L as<- <- <-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Yir entry(strlit "a") [a;b;c;d])by(unfold entry,Yir,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:Yir entry(strlit "b") [e;f;g;h])by(unfold entry,Yir,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YaQK entry _ _ _ _ _ _ _ _ A B)as(r0&r1&r2&r3&k&Out&Small&Sum);change(evaluate(Yi guestFn_u256_add_carry,entry)=(Some(panSem.Return ret),u))in Run;rewrite Run in Out;injection Out as ->.
set(st:=set_var(strlit "s") (packed[r0;r1;r2;r3;k]) (set_locals(locals s)u))in*.
assert(S:Yir st(strlit "s") [r0;r1;r2;r3;k])by(unfold st,Yir;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(evaluate(panLang.Return(YaM7(strlit "s")),st)=(Some(panSem.Return v),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite(YaM8 _ _ _ _ _ _ _ S)in Tail;injection Tail as<- _.
unfold number;do 4 eexists;split;[reflexivity|rewrite Sum;apply YaS2,Small].
Qed.
Theorem YaS4 {F} (s t:state 64 F)a b c d e f g h v:code s=Yh ->Yir s(strlit "x") [a;b;c;d] ->Yir s(strlit "m") [e;f;g;h] ->evaluate(Yi guestFn_mod_half,s)=(Some(panSem.Return v),t) ->number v(YaS1(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])).
Proof.
intros C X M E;change(Yi guestFn_mod_half)with(Seq(If(YaLo(strlit "x")) (panLang.Return(YaLn(strlit "x")))panLang.Skip)YaMA)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite(YaOn _ _ _ _ _ _ X)in E.
unfold YaS1;destruct(N.even _)eqn:Even.
- change(negb(bool_decide(YQA true=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;rewrite(YaLq _ _ _ _ _ _ X)in E;injection E as<- _.
unfold number;do 4 eexists;split;[reflexivity|exact(YaLP[a;b;c;d])].
- change(negb(bool_decide(YQA false=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;exact(YaS3 s t _ _ _ _ _ _ _ _ v C X M E).
Qed.
End Qa2J.
Module Qa2K.
Import Base.
Import Qa24 Qa25 Qa2B Qa2F.
Open Scope N_scope.
Fixpoint split_digits(count:nat)n:=match count with O=>[] |S k=>YDx n::split_digits k(YZD n)end.
Lemma YaS5 k n:List.length(split_digits k n)=k.
Proof. revert n;induction k;intros;cbn;auto. Qed.
Lemma split_value k n:n<base32^N.of_nat k ->Yve(split_digits k n)=n.
Proof.
revert n;induction k as[|k IH];intros n Fits.
- change(n<1)in Fits;change(0=n);lia.
- rewrite Nat2N.inj_succ,N.pow_succ_r' in Fits.
change(YDx n+base32*Yve(split_digits k(YZD n))=n).
rewrite IH;[symmetry;apply YaQ1|apply N.div_lt_upper_bound;[discriminate|exact Fits]].
Qed.
Definition bn_mul a b:=YaRY(split_digits 8 a) (split_digits 8 b).
Definition equivalent a b:=a mod Yhs=b mod Yhs.
Lemma YaS6 a b:a<Yhs ->b<Yhs ->bn_mul a b<Yhs/\ equivalent(YBn*bn_mul a b) (a*b).
Proof.
intros A B;assert(P:Yhs<base32^8)by(vm_compute;reflexivity).
pose proof(YaRZ(split_digits 8 a) (split_digits 8 b) (YaS5 8 a) (YaS5 8 b))as H.
rewrite(split_value 8 a ltac:(change(a<base32^8);lia)),(split_value 8 b ltac:(change(b<base32^8);lia))in H;exact(H A B).
Qed.
Lemma YaS7 a b k:equivalent a b ->equivalent(a*k) (b*k).
Proof. unfold equivalent;intro H;rewrite(N.Div0.mul_mod a k Yhs),(N.Div0.mul_mod b k Yhs),H;reflexivity. Qed.
Definition YId:N:=20988524275117001072002809824448087578619730785600314334253784976379291040311.
Definition Y1C:N:=14921786541159648185948152738563080959093619838510245177710943249661917737183.
Local Opaque bn_mul.
Lemma YaS8 a b:a<Yhs ->b<Yhs ->equivalent(bn_mul a b) (a*b*YId).
Proof.
intros A B;destruct(YaS6 a b A B)as[_ H].
pose proof(YaS7 _ _ YId H)as Scaled.
rewrite<-N.mul_assoc,(N.mul_comm(bn_mul a b)YId),N.mul_assoc in Scaled.
unfold equivalent in*;rewrite<-Scaled,N.Div0.mul_mod.
change((YBn*YId)mod Yhs)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
 
Theorem YaS9 top lead inv:top<Yhs ->lead<Yhs ->inv<Yhs ->equivalent(inv*lead)1 ->bn_mul(bn_mul top(bn_mul inv Y1C))lead=top.
Proof.
intros T L I Unit.
assert(S:Y1C<Yhs)by(vm_compute;reflexivity).
pose proof(proj1(YaS6 _ _ I S))as IS.
pose proof(proj1(YaS6 _ _ T IS))as QS.
pose proof(proj1(YaS6 _ _ QS L))as Reduced.
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv Y1C))lead)top).
{ eapply eq_trans;[exact(YaS8 _ _ QS L)|].
pose proof(YaS7 _ _(lead*YId) (YaS8 _ _ T IS))as Q.
replace(bn_mul top(bn_mul inv Y1C)*lead*YId)with(bn_mul top(bn_mul inv Y1C)*(lead*YId))by ring.
eapply eq_trans;[exact Q|].
pose proof(YaS7 _ _(top*YId*lead*YId) (YaS8 _ _ I S))as C.
replace(top*bn_mul inv Y1C*YId*(lead*YId))with(bn_mul inv Y1C*(top*YId*lead*YId))by ring.
eapply eq_trans;[exact C|].
replace(inv*Y1C*YId*(top*YId*lead*YId))with((inv*lead)*(Y1C*YId^3*top))by(change(YId^3)with(YId*YId*YId);ring).
eapply eq_trans;[exact(YaS7 _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(YaS7(Y1C*YId^3)1 top ltac:(vm_compute;reflexivity))as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite !N.mod_small in Eq by assumption;exact Eq.
Qed.
End Qa2K.
Module Qa2L.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21.
Definition Y2t x y m:=if x<?y then x+m-y else x-y.
Lemma YaSA x y m:x<y ->y<m ->x<m ->m<YT7 ->
(YaRx x y+m)mod YT7=x+m-y.
Proof.
intros XY YM XM M;unfold YaRx;rewrite(proj2(N.ltb_lt _ _)XY).
replace(YT7+x-y+m)with((x+m-y)+1*YT7)by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.
Definition YaSB:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");Var Local(strlit "m")]:prog 64.
Lemma YaSC {F} (s t:state 64 F)d m v:code s=Yh ->YoG s(strlit "d")d ->YoG s(strlit "m")m ->evaluate(Seq YaSB(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->number v((d+m)mod YT7).
Proof.
intros C D M E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaSB,s))as[[res|]u]eqn:Step.
- injection E as ->_;exfalso;exact(YaMY _ _ _ _ _ _ Step).
- destruct(YaMW _ _ _ _ _ Step)as(args&p&ls&sh&w&z&A&L&Run&Slots).
pose proof(@YaS0 F s _ _ d m args p ls sh w z C D M A L Run)as Out.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Slots,FLOOKUP_UPDATE in E.
change((if size_of_sh_with_ctxt(structs u)(shape_of w)<=?32 then(Some(panSem.Return w),empty_locals u)else(Some Error,u))=(Some(panSem.Return v),t))in E.
destruct(size_of_sh_with_ctxt(structs u)(shape_of w)<=?32);[injection E as ->_;exact Out|discriminate E].
Qed.
Theorem YaSD {F} (s t:state 64 F)x y m v:code s=Yh ->YoG s(strlit "x")x ->YoG s(strlit "y")y ->YoG s(strlit "m")m ->x<m ->y<m ->m<YT7 ->evaluate(Yi guestFn_mod_sub,s)=(Some(panSem.Return v),t) ->number v(Y2t x y m).
Proof.
intros C X Y M Xb Yb Mb E;cbn[Yi guestFn_mod_sub body]in E.
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP6 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
set(mid:=set_var(strlit "lt") (ValWord(YQA(x<?y))) (set_locals(locals s)u))in*.
assert(Xm:YoG mid(strlit "x")x/\ YoG mid(strlit "y")y/\ YoG mid(strlit "m")m).
{ unfold mid,YoG;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm&Ym&Mm).
destruct(YQb _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaRy F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in*.
assert(Cst:code st=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:YoG st(strlit "d") (YaRx x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
assert(Mst:YoG st(strlit "m")m)by(unfold st,YoG;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mm).
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(if x<?y then n2w 1 else n2w 0))).
{ unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(x<?y);reflexivity. }
change(evaluate(Seq(If guard YaSB panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
unfold Y2t;destruct(N.ltb_spec x y)as[Lt|Ge].
- rewrite<-(YaSA x y m Lt Yb Xb Mb);apply(YaSC st fin _ _ v Cst Dst Mst).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Rest.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Rest;cbn iota in Rest;rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
change(evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return v),fin))in Rest.
destruct Dst as(w&W&Nw);rewrite evaluate_eqn in Rest;cbn[evaluate_body eval]in Rest;rewrite W in Rest.
destruct(size_of_sh_with_ctxt(structs st)(shape_of w)<=?32);[injection Rest as ->_|discriminate Rest].
unfold YaRx in Nw;rewrite(proj2(N.ltb_ge _ _)Ge)in Nw;exact Nw.
Qed.
End Qa2L.
Module Qa2M.
Import Base.
Import Qa24 Qa2K Qa2J Qa2L.
Open Scope N_scope.
Definition represents a u x:=x<Yhs/\ equivalent(a*x)u.
Lemma YaSE a b k:equivalent a b ->equivalent(a+k) (b+k).
Proof. unfold equivalent;intro H;rewrite(N.Div0.add_mod a k),(N.Div0.add_mod b k),H;reflexivity. Qed.
Lemma YaSF a b k:equivalent(a+k) (b+k) ->equivalent a b.
Proof.
intro H;pose proof(YaSE _ _(Yhs-k mod Yhs)H)as E;unfold equivalent in*.
rewrite<-!N.add_assoc in E.
assert(K:(k+(Yhs-k mod Yhs))mod Yhs=0).
{ rewrite<-(N.Div0.add_mod_idemp_l k(Yhs-k mod Yhs)Yhs),(N.add_comm(k mod Yhs)),N.sub_add by(apply N.lt_le_incl,N.mod_lt;vm_compute;discriminate);apply N.Div0.mod_same. }
rewrite(N.Div0.add_mod a),(N.Div0.add_mod b),K,!N.add_0_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma YaSG x y:equivalent(x*2) (y*2) ->equivalent x y.
Proof.
intro H;pose proof(YaS7 _ _((Yhs+1)/2)H)as E.
rewrite<-!N.mul_assoc in E;change(2*((Yhs+1)/2))with(1+1*Yhs)in E.
unfold equivalent in*;rewrite(N.Div0.mul_mod x),(N.Div0.mul_mod y),N.Div0.mod_add in E;change(1 mod Yhs)with 1 in E;rewrite !N.mul_1_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma YaSH x:let z:=YaS1 x Yhs in
z*2=if N.even x then x else x+Yhs.
Proof.
unfold YaS1;destruct(N.even x)eqn:Ex.
- apply N.even_spec in Ex as[j ->];rewrite N.div2_double;lia.
- assert(Even:N.even(x+Yhs)=true)by(rewrite N.even_add,Ex;reflexivity).
apply N.even_spec in Even as[j Eq];rewrite Eq,N.div2_double;lia.
Qed.
Lemma YaSI a u x:N.even u=true ->represents a u x ->represents a(N.div2 u) (YaS1 x Yhs).
Proof.
intros Even[Bound Rep];pose proof(YaSH x)as Balance.
assert(Pos:0<Yhs)by(vm_compute;reflexivity).
change(YaS1 x Yhs*2=if N.even x then x else x+Yhs)in Balance;split;[destruct(N.even x);lia|].
apply YaSG;rewrite<-N.mul_assoc,Balance;apply N.even_spec in Even as[k Eq].
assert(U:N.div2 u*2=u)by(rewrite Eq,N.div2_double;lia);rewrite U.
destruct(N.even x);[exact Rep|];rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rep.
Qed.
Lemma YaSJ a u v x y:v<=u ->represents a u x ->represents a v y ->represents a(u-v) (Y2t x y Yhs).
Proof.
intros Le[X Rx] [Y Ry];split.
- unfold Y2t;destruct(N.ltb_spec x y);lia.
- apply(YaSF _ _ v).
replace(u-v+v)with u by lia.
assert(E:equivalent(a*Y2t x y Yhs+v) (a*Y2t x y Yhs+a*y)).
{ rewrite(N.add_comm _ v),(N.add_comm _(a*y));apply YaSE;symmetry;exact Ry. }
eapply eq_trans;[exact E|];rewrite<-N.mul_add_distr_l.
unfold Y2t;destruct(N.ltb_spec x y).
+replace(x+Yhs-y+y)with(x+Yhs)by lia;rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rx.
+replace(x-y+y)with x by lia;exact Rx.
Qed.
Lemma YaSK a:represents a a 1/\ represents a Yhs 0.
Proof.
unfold represents,equivalent;rewrite N.mul_1_r,N.mul_0_r,N.Div0.mod_same;repeat split;vm_compute;reflexivity.
Qed.
End Qa2M.
Module Qa2N.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW.
Definition YaSL {F} (s:state 64 F)a key aux:=exists u x,YoG s key u/\ YoG s aux x/\ represents a u x.
Lemma YaSM {F} (s t:state 64 F)a key aux:FLOOKUP(locals t)key=FLOOKUP(locals s)key ->FLOOKUP(locals t)aux=FLOOKUP(locals s)aux ->YaSL s a key aux ->YaSL t a key aux.
Proof. intros K A(u&x&U&X&P);exists u,x;split;[apply(YaPE s);assumption|split;[apply(YaPE s);assumption|exact P]]. Qed.
Lemma YaSN {F} (s t:state 64 F)aux x m:code s=Yh ->YoG s aux x ->YoG s(strlit "m")m ->evaluate(YaMG aux,s)=(None,t) ->YoG t aux(YaS1 x m).
Proof.
intros C(v&V&a&b&c&d& -> & <-) (w&W&e&f&g&h& -> & <-)E.
destruct(YaMW _ _ _ _ _ E)as(args&p&ls&sh&ret&u&A&L&Run&Slots).
cbn[extra.OPT_MMAP eval]in A;rewrite V,W in A;injection A as<-.
rewrite C,(YaM6(strlit "mod_half") (strlit "x") (strlit "m") (Yi guestFn_mod_half)Yg7 a b c d e f g h ltac:(discriminate)YaMH)in L;injection L as<- <- <-.
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(YaS4 entry u _ _ _ _ _ _ _ _ ret C);[| |exact Run].
all:unfold entry,Yir,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaSO {F} (s t:state 64 F)key aux a b c d x m:key<>aux ->key<>strlit "m" ->code s=Yh ->Yir s key[a;b;c;d] ->YoG s aux x ->YoG s(strlit "m")m ->evaluate(YaLp key aux,s)=(None,t) ->YoG t aux(YaS1 x m).
Proof.
intros D K C H X M E;unfold YaLp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(YaLq _ _ _ _ _ _ H)in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
set(mid:=set_var key(packed(half_limbs[a;b;c;d]))s).
apply(YaSN mid t aux x m C);[| |exact E].
all:apply(YaPE s);try assumption;unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YaSP {F} (s t:state 64 F)a key aux:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yh ->YoG s(strlit "m")Yhs ->YaSL s a key aux ->evaluate(YaLw key aux,s)=(None,t) ->YaSL t a key aux/\ YoG t(strlit "m")Yhs/\ other_locals key aux s t.
Proof.
intros D K J;remember(clock s)as k eqn:Clock;revert s t Clock.
induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t Clock C M Side E.
destruct Side as(n&x&U&X&Rep);pose proof U as(v&V&i&j&l&o& -> &Eq).
assert(H:Yir s key[i;j;l;o])by exact V.
unfold YaLw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaOn _ _ _ _ _ _ H),Eq in E.
destruct(N.even n)eqn:Even;cbn[YQA ValWord bool_decide negb]in E.
2:{ injection E as<-;split;[exists n,x;auto|split;[exact M|red;reflexivity]]. }
destruct(clock s=?0)eqn:Valid;[discriminate E|apply N.eqb_neq in Valid];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaLp key aux,dec_clock s))as[r u]eqn:Step.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaOo(dec_clock s)u key aux r i j l o D K J C H(YaPO s _ _ X) (YaPO s _ _ M)Step nt)as[-> [Hu[Qu Keep]]].
assert(Mu:YoG u(strlit "m")Yhs)by(apply(YaPE s);[apply Keep;congruence|exact M]).
pose proof(YaSO(dec_clock s)u key aux i j l o x Yhs D K C H X M Step)as Xu.
assert(Uu:YoG u key(N.div2 n)).
{ eexists;split;[exact Hu|];unfold number;do 4 eexists;split;[reflexivity|rewrite<-Eq;exact(YaLP[i;j;l;o])]. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Mu
ltac:(exists(N.div2 n),(YaS1 x Yhs);split;[exact Uu|split;[exact Xu|apply YaSI;assumption]])E)as(Post&Mod&Tail).
split;[exact Post|split;[exact Mod|intros name NK NA;rewrite Tail,Keep by assumption;reflexivity]].
Qed.
End Qa2N.
Module Qa2O.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20.
Lemma YaSQ {F} (s t:state 64 F)aux other x y m:code s=Yh ->YoG s aux x ->YoG s other y ->YoG s(strlit "m")m ->x<m ->y<m ->m<YT7 ->evaluate(panLang.Call(Some(Some(Local,aux),None))(strlit "mod_sub") [Var Local aux;Var Local other;Var Local(strlit "m")],s)=(None,t) ->YoG t aux(Y2t x y m).
Proof.
intros C(a&A&X) (b&B&Y) (c&M&Mod)Xb Yb Mb E.
destruct(YaMW _ _ _ _ _ E)as(args&p&ls&sh&ret&u&Vs&L&Run&Slots).
cbn[extra.OPT_MMAP eval]in Vs;rewrite A,B,M in Vs;injection Vs as<-.
assert(D:FLOOKUP Yh(strlit "mod_sub")=Some([(strlit "x",Yg7);(strlit "y",Yg7);(strlit "m",Yg7)],(Yi guestFn_mod_sub,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(YaSD entry u x y m ret C);try assumption.
all:unfold YoG,entry;cbn[locals set_locals];repeat rewrite FLOOKUP_UPDATE;first[exists a;split;[reflexivity|exact X]|exists b;split;[reflexivity|exact Y]|exists c;split;[reflexivity|exact Mod]].
Qed.
Definition YaSR {F} (s:state 64 F)a:=YaSL s a u_key x1_key/\ YaSL s a v_key x2_key/\ YoG s(strlit "m")Yhs.
Lemma YaSS {F} (s t:state 64 F)a:
(forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YaSR s a ->YaSR t a.
Proof.
intros Keep(U&V&M);split;[eapply(YaSM s);[apply Keep;discriminate|apply Keep;discriminate|exact U]|].
split;[eapply(YaSM s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|apply(YaPE s);[apply Keep;discriminate|exact M]].
Qed.
Lemma YaST {F} (s t:state 64 F)a key other aux aux2 u v x y:key<>aux ->key<>aux2 ->key<>strlit "m" ->code s=Yh ->YoG s key u ->YoG s other v ->YoG s aux x ->YoG s aux2 y ->YoG s(strlit "m")Yhs ->represents a u x ->represents a v y ->v<=u ->evaluate(YaP8 key other aux aux2,s)=(None,t) ->YaSL t a key aux/\ other_locals key aux s t.
Proof.
intros D D2 DM C U V X Y M Rx Ry Le E.
destruct(YaP9 s t key other aux aux2 u v D C U V Le E)as(New&Q&Keep).
unfold YaP8 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[r|]st]eqn:B;[discriminate E|].
destruct(YaMW _ _ _ _ _ B)as(args&p&ls&sh&ret&z&A&L&Run&Slots).
assert(Move:forall k n,k<>key ->YoG s k n ->YoG st k n)by(intros k n Diff;apply YaPE;rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cs:code st=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
pose proof(YaSQ st t aux aux2 x y Yhs Cs(Move aux x ltac:(congruence)X) (Move aux2 y ltac:(congruence)Y) (Move(strlit "m")Yhs ltac:(congruence)M) (proj1 Rx) (proj1 Ry)ltac:(vm_compute;reflexivity)E)as Updated.
split;[exists(u-v),(Y2t x y Yhs);split;[exact New|split;[exact Updated|apply YaSJ;assumption]]|exact Keep].
Qed.
Theorem YaSU {F} (s t:state 64 F)a:code s=Yh ->YaSR s a ->evaluate(YaOu,s)=(None,t) ->YaSR t a.
Proof.
intros C I E;rewrite YaPI in E.
destruct(YQb _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&z&last&Args&L&Run&Branch&End).
destruct I as[(u&x&U&X&Rx) [(v&y&V&Y&Ry)M]].
pose proof(@YaP6 F s u_key v_key u v args p ls sh ret z C U V Args L Run)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YQA(u<?v))) (set_locals(locals s)z))in*.
assert(Move:forall key n,key<>strlit "ult" ->YoG s key n ->YoG entry key n)by(intros key n D;apply YaPE;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ce:code entry=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
apply(YaSS last);[intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence|].
unfold YaPH in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YQA(u<?v))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(u<?v)eqn:Ord;cbn[YQA ValWord word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YaST entry last a v_key u_key x2_key x1_key v u y x ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ce(Move v_key v ltac:(discriminate)V) (Move u_key u ltac:(discriminate)U) (Move x2_key y ltac:(discriminate)Y) (Move x1_key x ltac:(discriminate)X) (Move(strlit "m")Yhs ltac:(discriminate)M)Ry Rx ltac:(lia)Branch)as[New Keep].
split;[exists u,x;split;[|split;[|exact Rx]]; (eapply(YaPE entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
split;[exact New|eapply(YaPE entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]]].
- apply N.ltb_ge in Ord.
destruct(YaST entry last a u_key v_key x1_key x2_key u v x y ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ce(Move u_key u ltac:(discriminate)U) (Move v_key v ltac:(discriminate)V) (Move x1_key x ltac:(discriminate)X) (Move x2_key y ltac:(discriminate)Y) (Move(strlit "m")Yhs ltac:(discriminate)M)Rx Ry Ord Branch)as[New Keep].
split;[exact New|];split;[exists v,y;split;[|split;[|exact Ry]]; (eapply(YaPE entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
eapply(YaPE entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]].
Qed.
End Qa2O.
Module Qa2P.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Definition YaSV:=match Yi guestFn_calculate_message_call_gas with|DecCall _ _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition YaSW:=panLang.Return(panLang.RStruct[Op Add[Var Local(strlit "g");Var Local(strlit "extra_gas")];Op Add[Var Local(strlit "g");Var Local(strlit "stipend")]]):prog 64.
Lemma YaSX {F} (s t:state 64 F)g extra stipend out:Ya s(strlit "g")g ->Ya s(strlit "extra_gas")extra ->Ya s(strlit "stipend")stipend ->evaluate(YaSW,s)=(Some(panSem.Return out),t) ->out=panSem.RStruct[ValWord(g+extra)%w;ValWord(g+stipend)%w].
Proof.
intros G E S Run;apply Yt3 in Run;cbn[eval extra.OPT_MMAP]in Run;rewrite !G,E,S in Run.
change(Some(panSem.RStruct[ValWord(g+(extra+n2w 0))%w;ValWord(g+(stipend+n2w 0))%w])=Some out)in Run.
rewrite !(proj1 WORD_ADD_0)in Run;congruence.
Qed.
Ltac msg_locals:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;cbn;assumption||reflexivity.
Lemma YaSY {F} (s t:state 64 F)g mx stipend out:Ya s(strlit "g")g ->Ya s(strlit "mx")mx ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "stipend")stipend ->evaluate(Seq(If(Cmp Lower(Var Local(strlit "mx")) (Var Local(strlit "g")))
(Assign Local(strlit "g") (Var Local(strlit "mx")))panLang.Skip)YaSW,s)=(Some(panSem.Return out),t) ->let f:=if w2n mx<? w2n g then mx else g in out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w].
Proof.
intros G M Z S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite M,G in Run.
cbn[ValWord word_cmp]in Run;rewrite word_lo_w2n in Run;destruct(w2n mx<? w2n g).
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite M in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
pose proof(YaSX(set_var(strlit "g") (ValWord mx)s)t mx(n2w 0)stipend out ltac:(msg_locals)ltac:(msg_locals)ltac:(msg_locals)Run)as H;rewrite(proj1 WORD_ADD_0)in H;exact H.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;pose proof(YaSX _ _ _ _ _ _ G Z S Run)as H;rewrite(proj1 WORD_ADD_0)in H;exact H.
Qed.
Theorem YaSZ {F} (s t:state 64 F)left request stipend out:Ya s(strlit "gas_left")left ->Ya s(strlit "gas")request ->Ya s(strlit "stipend")stipend ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "memory_cost") (n2w 0) ->evaluate(YaSV,s)=(Some(panSem.Return out),t) ->exists f,out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min(w2n request) (w2n left-w2n left/64).
Proof.
intros L R S X M E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(avail&u&A&Tail&_).
cbn[eval extra.OPT_MMAP]in A;rewrite L,M,X in A.
change(Some(ValWord((left-n2w 0)-n2w 0)%w)=Some avail)in A.
assert(sub0:forall w:word 64,(w-n2w 0)%w=w)by(intro w;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
rewrite !sub0 in A;injection A as<-.
set(st:=set_var(strlit "avail") (ValWord left)s)in*.
assert(Av:Ya st(strlit "avail")left)by(unfold st;msg_locals).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(mx&v&B&Next&_).
cbn[eval extra.OPT_MMAP]in B;rewrite !Av in B.
change(Some(ValWord(left-word_lsr left 6)%w)=Some mx)in B;injection B as<-.
set(limit:=(left-word_lsr left 6)%w)in*.
set(st':=set_var(strlit "mx") (ValWord limit)st)in*.
assert(Rq:Ya st' (strlit "gas")request)by(unfold st',st;msg_locals).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(g&z&Val&Run&_).
change(FLOOKUP(locals st') (strlit "gas")=Some g)in Val;rewrite Rq in Val;injection Val as<-.
set(entry:=set_var(strlit "g") (ValWord request)st')in*.
pose proof(YaSY entry z request limit stipend out ltac:(unfold entry,st',st;msg_locals)ltac:(unfold entry,st',st;msg_locals)ltac:(unfold entry,st',st;msg_locals)ltac:(unfold entry,st',st;msg_locals)Run)as Result.
assert(Bound:w2n limit=w2n left-w2n left/64).
{ unfold limit;rewrite word_sub_w2n;[rewrite w2n_lsr;reflexivity|].
apply WORD_LS;rewrite w2n_lsr;change(w2n left/64<=w2n left);apply N.div_le_upper_bound;lia. }
destruct(N.ltb_spec(w2n limit) (w2n request));[exists limit|exists request];split;try exact Result;lia.
Qed.
End Qa2P.
Module QGz.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import Qa2P.
Lemma YaSa {F} (s t:state 64 F)out:Ya s(strlit "a") (n2w 0) ->Ya s(strlit "b") (n2w 0) ->evaluate(Yi guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 0).
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum&u&V&Run&_).
cbn[eval extra.OPT_MMAP]in V;rewrite A,B in V;change(Some(ValWord(n2w 0))=Some sum)in V;injection V as<-.
set(entry:=set_var(strlit "s") (ValWord(n2w 0))s)in*.
assert(S:Ya entry(strlit "s") (n2w 0))by(unfold entry;msg_locals).
assert(X:Ya entry(strlit "a") (n2w 0))by(unfold entry;msg_locals).
assert(G:eval entry(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite S,X;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
change(evaluate(panLang.Return(Var Local(strlit "s")),entry)=(Some(panSem.Return out),u))in Tail.
apply Yt3 in Tail;change(FLOOKUP(locals entry) (strlit "s")=Some out)in Tail;rewrite S in Tail;congruence.
Qed.
Definition YaSb:=match Yi guestFn_calculate_message_call_gas with|DecCall _ _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition forwarded(request left stipend:word 64)out:=exists f:word 64,out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min(w2n request) (w2n left-w2n left/64).
Lemma YaSc {F} (s t:state 64 F)left request stipend out:code s=Yh ->Ya s(strlit "gas_left")left ->Ya s(strlit "gas")request ->Ya s(strlit "stipend")stipend ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "memory_cost") (n2w 0) ->evaluate(YaSb,s)=(Some(panSem.Return out),t) ->forwarded request left stipend out.
Proof.
intros C L R S X M E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&mid&z&Args&D&Call&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,M in Args;injection Args as<-.
assert(Found:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>pose proof(YaSa entry mid val ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call)as ->end.
set(entry:=set_var(strlit "need") (ValWord(n2w 0)) (set_locals(locals s)mid))in*.
assert(Need:Ya entry(strlit "need") (n2w 0))by(unfold entry;msg_locals).
assert(Gl:Ya entry(strlit "gas_left")left)by(unfold entry;msg_locals).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite Gl,Need in Tail.
cbn[ValWord word_cmp]in Tail;rewrite word_lo_w2n in Tail;change(w2n(n2w 0:word 64))with 0 in Tail.
assert(Z:(w2n left<? 0)=false)by(apply N.ltb_ge;lia);rewrite Z in Tail;change(bool_decide(n2w 0=n2w 0:>word 64))with true in Tail.
rewrite(evaluate_eqn panLang.Skip)in Tail.
exact(YaSZ entry z left request stipend out Gl ltac:(unfold entry;msg_locals)ltac:(unfold entry;msg_locals)ltac:(unfold entry;msg_locals)ltac:(unfold entry;msg_locals)Tail).
Qed.
Definition YJi:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)] :v 64.
Lemma YaSd {F} (s t:state 64 F)out:FLOOKUP(locals s) (strlit "a")=Some YJi ->evaluate(Yi guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 1).
Proof.
intros V E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv[Yi guestFn_u256_is_zero body]in p in
lazymatch form with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite !V;reflexivity)end end.
pose proof(guard_return _ _ _ _ _ _ _ G E)as B;change(Some(ValWord(n2w 1))=Some out)in B;congruence.
Qed.
Lemma YaSe {F} (s mid:state 64 F)args pc ls rt val:code s=Yh ->FLOOKUP(locals s) (strlit "value")=Some YJi ->extra.OPT_MMAP(eval s) [Var Local(strlit "value")]=Some args ->lookup_code(code s) (strlit "u256_is_zero")args=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->val=ValWord(n2w 1).
Proof.
intros C V A D E;cbn[extra.OPT_MMAP eval]in A;rewrite V in A;injection A as<-.
assert(Found:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of E with evaluate(_,?entry)=_=>exact(YaSd entry mid val ltac:(vm_compute;reflexivity)E)end.
Qed.
Theorem YaSf {F} (s t:state 64 F)left request out:code s=Yh ->Ya s(strlit "gas_left")left ->Ya s(strlit "gas")request ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "memory_cost") (n2w 0) ->evaluate(Yi guestFn_calculate_message_call_gas,s)=(Some(panSem.Return out),t) ->exists stipend, (stipend=n2w 0 \/stipend=n2w 2300) /\ (FLOOKUP(locals s) (strlit "value")=Some YJi ->stipend=n2w 0) /\ forwarded request left stipend out.
Proof.
intros C L R X M E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&mid&z&Args&Found&Call&Tail&_).
pose proof(fun Z=>YaSe s mid args pc ls rt val C Z Args Found Call)as Static.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(ini&u& [= <-] &Run&_).
set(vst:=set_var(strlit "vz")val(set_locals(locals s)mid))in*.
set(st:=set_var(strlit "stipend") (ValWord(n2w 0))vst)in*.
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
refine(YaSc _ u left request(n2w 2300)out _ _ _ _ _ _ Run);first[exact(eq_trans Cm C)|unfold st,vst;cbn[set_kvar];msg_locals].
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;exists(n2w 0);split;[left;reflexivity|];split;[reflexivity|].
refine(YaSc st u left request(n2w 0)out _ _ _ _ _ _ Run);first[exact(eq_trans Cm C)|unfold st,vst;msg_locals].
Qed.
End QGz.
Module QnY.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import QGz Qa2P.
Lemma YaSg(a b:word 64) :word_or a b=n2w 0 ->a=n2w 0/\ b=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold word_or in E;rewrite w2n_n2w in E;change(w2n(n2w 0:word 64))with 0 in E.
assert(log_bound:forall w:word 64,N.log2(w2n w)<64).
{ intro w;pose proof(w2n_lt w)as B;change(w2n w<2^64)in B;destruct(N.eq_dec(w2n w)0)as[->|nz];[reflexivity|apply(proj1(N.log2_lt_pow2(w2n w)64 ltac:(lia)));exact B]. }
rewrite N.mod_small in E by(change(N.lor(w2n a) (w2n b)<2^64);destruct(N.eq_dec(N.lor(w2n a) (w2n b))0)as[->|nz];[reflexivity|apply(proj2(N.log2_lt_pow2(N.lor(w2n a) (w2n b))64 ltac:(lia)));rewrite N.log2_lor;pose proof(log_bound a);pose proof(log_bound b);lia]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite<- (n2w_w2n a),A|rewrite<- (n2w_w2n b),B];reflexivity.
Qed.
Definition Yi2(a b c d:word 64) :=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Lemma YaSh {F} (s t:state 64 F)a b c d out:FLOOKUP(locals s) (strlit "a")=Some(Yi2 a b c d) ->Yi2 a b c d<>YJi ->evaluate(Yi guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 0).
Proof.
intros V nz E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv[Yi guestFn_u256_is_zero body]in p in
lazymatch form with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(n2w 0)))end end.
{ cbn[eval extra.OPT_MMAP];rewrite !V.
change(Some(ValWord(if bool_decide(word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
destruct(bool_decide _)eqn:Z;[|reflexivity];apply bool_decide_spec in Z.
apply YaSg in Z as[->Z];apply YaSg in Z as[->Z];apply YaSg in Z as[->Z];apply YaSg in Z as[->_];contradiction nz;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G E)as Tail;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return out),t))in Tail.
apply Yt3 in Tail;injection Tail as<-;reflexivity.
Qed.
End QnY.
