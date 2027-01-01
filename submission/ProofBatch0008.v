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
Import Qa1d Qa1e Qa1f QN Qa1g Qa1a Qa1y.
Lemma YaOo {F} (s:state 64 F)key a b c d:Yi0 s key[a;b;c;d] ->eval s(YaLo key)=Some(ValWord(YSy(N.even(limbs_value[a;b;c;d])))).
Proof.
intro H;unfold Yi0 in H;cbn[YaLo YSE eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=Some(ValWord(YSy(N.even(limbs_value[a;b;c;d]))))).
change(limbs_value[a;b;c;d])with(w2n a+18446744073709551616*limbs_value[b;c;d]).
rewrite N.even_add,N.even_mul.
change(N.even 18446744073709551616)with true. rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition other_locals {F} key aux(s t:state 64 F) :=forall name,name<>key ->name<>aux ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Local Opaque evaluate Yi.
Lemma YaOp {F} (s t:state 64 F)key aux r a b c d:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yi ->Yi0 s key[a;b;c;d] ->YNI s aux ->YNI s(strlit "m") ->evaluate(YaLp key aux,s)=(r,t) ->r<>Some TimeOut ->r=None/\ Yi0 t key(half_limbs[a;b;c;d]) /\ YNI t aux/\ other_locals key aux s t.
Proof.
intros D K M C H A Mod E nt;unfold YaLp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(YaLq _ _ _ _ _ _ H)in E.
set(value:=packed(half_limbs[a;b;c;d])).
assert(V:is_valid_value s Local key value=true).
{ unfold is_valid_value;cbn[lookup_kvar];unfold Yi0 in H;rewrite H;apply bool_decide_spec;reflexivity. }
change(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d])))with value in E.
rewrite V in E;set(entry:=set_var key value s).
assert(keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name diff;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(keep_quad:forall name,name<>key ->YNI s name ->YNI entry name).
{ intros name diff(i&j&k&l&W);exists i,j,k,l;unfold Yi0;rewrite keep by exact diff;exact W. }
destruct(YaMI entry aux r t C(keep_quad aux ltac:(congruence)A) (keep_quad(strlit "m")ltac:(congruence)Mod)E nt)as[-> [At Rest]];split;[reflexivity|];split.
- unfold Yi0;rewrite Rest by exact D;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- split;[exact At|];intros name NK NA;rewrite Rest by exact NA;apply keep,NK.
Qed.
Inductive halves_to:N->N->Prop:= |stop_odd x:N.even x=false ->halves_to x x|strip_even x y:N.even x=true ->halves_to(N.div2 x)y ->halves_to x y.
Lemma YaOq x y:halves_to x y ->0<x/\ N.odd y=true/\ YaLI y<=YaLI x.
Proof.
intro T;induction T as[x O|x y E next(P&O&R)].
- split;[destruct x;[discriminate|lia]|];split;[rewrite<-N.negb_even,O;reflexivity|lia].
- assert(0<x)as X by(destruct x;[inversion P|lia]).
pose proof(YaLK x X E);repeat split;assumption||lia.
Qed.
Theorem YaOr {F} key aux(s t:state 64 F)a b c d:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yi ->Yi0 s key[a;b;c;d] ->YNI s aux ->YNI s(strlit "m") ->evaluate(YaLw key aux,s)=(None,t) ->exists i j k l,Yi0 t key[i;j;k;l] /\ halves_to(limbs_value[a;b;c;d]) (limbs_value[i;j;k;l]) /\ YNI t aux/\ other_locals key aux s t.
Proof.
intros D K M;remember(clock s)as n eqn:Eq;revert s t a b c d Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d Eq Code H A Mod E.
unfold YaLw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaOo _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d]))eqn:G;cbn[YSy ValWord bool_decide negb]in E.
2:{ injection E as<-;exists a,b,c,d;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E.
destruct(evaluate(YaLp key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaOp(dec_clock s)u _ _ _ _ _ _ _ D K M Code H A Mod B nt)as[-> [W[Au Keep]]].
assert(Mu:YNI u(strlit "m")).
{ destruct Mod as(i&j&k&l&Mt);exists i,j,k,l;unfold Yi0;rewrite Keep by congruence;exact Mt. }
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YUe a b) (YUe b c) (YUe c d) (word_lsr d 1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au Mu E)as(i&j&k&l&Ht&Step&At&Tail).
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
Import QT Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e Qb4 Qa1z Qa1g QQ Qmg QbQ Qbf Qbr QpF QmP.
Definition YaOs:=outer_step guestFn_modinv_bin.
Fixpoint seq_tail(n:nat) (p:prog 64) :=match n,p with S i,Seq _ tail=>seq_tail i tail|_,_=>p end.
Definition seq_head(p:prog 64):=match p with Seq head _=>head|_=>p end.
Definition YaOt:=seq_head YaOs.
Definition YaOu:=seq_head(seq_tail 1 YaOs).
Definition YaOv:=seq_tail 4 YaOs.
Definition u_key:=strlit "u". Definition v_key:=strlit "v".
Definition x1_key:=strlit "x1". Definition x2_key:=strlit "x2".
Lemma YaOw:YaOs=Seq YaOt(Seq YaOu(Seq(YaLw u_key x1_key) (Seq(YaLw v_key x2_key)YaOv))).
Proof. reflexivity. Qed.
Fixpoint guard_returns(p:prog 64) :=match p with If _ a b=>guard_returns a&&guard_returns b|panLang.Return _|panLang.Skip=>true|_=>false end.
Local Opaque evaluate.
Lemma YaOx {F} p:guard_returns p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->t=s.
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- now injection E.
- apply Bool.andb_true_iff in H as[L R];destruct(eval st e)as[[[w]|vs|nm vs]|];try discriminate E.
destruct(negb _);[exact(IHp1 L _ _ E)|exact(IHp2 R _ _ E)].
- destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Definition YaOy:=[strlit "u256_lt";strlit "u256_sub";strlit "u256_add";strlit "mod_sub"].
Definition inverse_table:=List.fold_left Yu6 YaOy YaLz.
Lemma YaOz {F} : @Yds F(YaN inverse_table).
Proof. apply(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)),YaM0. Qed.
Local Opaque inverse_table YaLz.
Definition YaP0:= (Ydp(YaN inverse_table)YaOt,Ydp(YaN inverse_table)YaOu,YaM1 u_key x1_key,YaM1 v_key x2_key,Ydp(YaN inverse_table)YaOv).
Definition YaP1:=match YaP0 with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e)))))))) |_=>None end.
Lemma YaP2 {F} key aux(s t:state 64 F)name:other_locals key aux s t ->name<>key ->name<>aux ->YNI s name ->YNI t name.
Proof. intros K D E(a&b&c&d&V);exists a,b,c,d;unfold Yi0;rewrite K by assumption;exact V. Qed.
Theorem YaP3 {F} price:YaP1=Some price ->forall(s:state 64 F),mapped s ->YNI s u_key ->YNI s v_key ->YNI s x1_key ->YNI s x2_key ->YNI s(strlit "m") ->Qb4.Ybr s YaOs price.
Proof.
intros Q s M U V X Y Mod;unfold YaP1,YaP0 in Q.
destruct(Ydp _ YaOt)as[a|]eqn:A;[|discriminate Q].
destruct(Ydp _ YaOu)as[b|]eqn:B;[|discriminate Q].
destruct(YaM1 u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(YaM1 v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(Ydp _ YaOv)as[e|]eqn:E;[|discriminate Q].
injection Q as<-;rewrite YaOw;apply Yr7.
- intros r t k;exact(@Yeg F _ YaOz _ _ A s r t k M).
- intros t T;rewrite(YaOx YaOt eq_refl s t T);apply Yr7.
+intros r u k;exact(@Yeg F _ YaOz _ _ B s r u k M).
+intros u T2;rewrite(YaOx YaOu eq_refl s u T2);apply Yr7.
*exact(@YaMN F u_key x1_key _ ltac:(discriminate)ltac:(discriminate)C s M U X Mod).
*intros mid Run;destruct U as(i&j&k&l&Us).
destruct(YaOr u_key x1_key s mid i j k l ltac:(discriminate)ltac:(discriminate)ltac:(discriminate) (proj1 M)Us X Mod Run)as(i' &j' &k' &l' &Ui&Half&X' &Keep).
pose proof(YI _ _ _ _ Run M)as Mmid.
apply Yr7.
-- apply(@YaMN F v_key x2_key _ ltac:(discriminate)ltac:(discriminate)D mid Mmid).
all:eapply YaP2;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Yeg F _ YaOz _ _ E last r t' k0(YI _ _ _ _ R Mmid)).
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
Import Qa1d Qa1e Qa1f QN Qft Qa1g Qj4 Qa1y Qa1a.
Definition number(v0:v 64)n:=exists a b c d,v0=quad a b c d/\ limbs_value[a;b;c;d]=n.
Definition YpC {F} (s:state 64 F)key n:=exists v,FLOOKUP(locals s)key=Some v/\ number v n.
Definition pair_contract {F} fn(pred:N->N->v 64->Prop) :=forall(s:state 64 F)k j a b args p ls sh ret t,code s=Yi ->YpC s k a ->YpC s j b ->extra.OPT_MMAP(eval s)[Var Local k;Var Local j]=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->pred a b ret.
Definition YaP4:=[(strlit "a",Yht);(strlit "b",Yht)].
Local Opaque Yi evaluate.
Lemma YaP5 {F} fn p sh(pred:N->N->v 64->Prop) :FLOOKUP Yi fn=Some(YaP4,(p,sh)) -> (forall(entry t:state 64 F)a b c d e f g h ret,Yi0 entry(strlit "a") [a;b;c;d] ->Yi0 entry(strlit "b") [e;f;g;h] ->evaluate(p,entry)=(Some(panSem.Return ret),t) ->pred(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])ret) -> @pair_contract F fn pred.
Proof.
intros D spec s k j n m args q ls shape ret t Code(v1&V1&a&b&c&d& -> & <-) (v2&V2&e&f&g&h& -> & <-)A L E.
cbn[extra.OPT_MMAP eval]in A;rewrite V1,V2 in A;injection A as<-.
rewrite Code,(YaM6 fn(strlit "a") (strlit "b")p sh a b c d e f g h ltac:(discriminate)D)in L.
injection L as<- <- <-;eapply spec;[| |exact E];unfold Yi0,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaP6 xs a b c d:packed xs=quad a b c d ->xs=[a;b;c;d].
Proof.
intro H;unfold packed,quad in H;injection H as H.
do 4(destruct xs as[|? xs];[discriminate H|]);destruct xs;injection H;congruence.
Qed.
Lemma YaP7 {F} : @pair_contract F(strlit "u256_lt") (fun a b v=>v=ValWord(YSy(a<?b))).
Proof.
eapply YaP5 with(p:=Yh guestFn_u256_lt)(sh:=One);[vm_compute;reflexivity|].
intros;match goal with A:Yi0 _ _ _,B:Yi0 _ _ _,E:evaluate _=_|- _=>rewrite(YaOm _ _ _ _ _ _ _ _ _ A B)in E;now injection E end.
Qed.
Lemma YaP8 {F} : @pair_contract F(strlit "u256_sub") (fun a b v=>b<=a ->number v(a-b)).
Proof.
eapply YaP5 with(p:=Yh guestFn_u256_sub)(sh:=Yht);[vm_compute;reflexivity|].
intros entry t a b c d e f g h ret X Y E order.
destruct(YaLk entry t _ _ _ _ _ _ _ _ ret X Y E order)as(rs&Out&Val).
destruct(YaMR _ _ _ E)as(i&j&k&l& ->).
assert(rs=[i;j;k;l])as ->by(apply YaP6;symmetry;exact Out).
exists i,j,k,l;auto.
Qed.
Import Qa1z.
Definition YaP9 key other aux aux2:prog 64:=Seq(panLang.Call(Some(Some(Local,key),None)) (strlit "u256_sub") [Var Local key;Var Local other]) (panLang.Call(Some(Some(Local,aux),None)) (strlit "mod_sub") [Var Local aux;Var Local aux2;Var Local(strlit "m")]).
Lemma YaPA {F} (s t:state 64 F)key other aux aux2 a b:key<>aux ->code s=Yi ->YpC s key a ->YpC s other b ->b<=a ->evaluate(YaP9 key other aux aux2,s)=(None,t) ->YpC t key(a-b) /\ YNI t aux/\ other_locals key aux s t.
Proof.
intros D C X Y order E;unfold YaP9 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[z|]mid]eqn:Sub;[discriminate E|].
destruct(YaMW _ _ _ _ _ Sub)as(args&p&ls&sh&v&u&A&L&B&S).
pose proof(@YaP8 F s key other a b args p ls sh v u C X Y A L B order)as Diff.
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
Import QT QJ1 QBL Qj4.
Local Opaque evaluate.
Open Scope N_scope.
Definition YaPB:=strlit "i".
Definition YaPC:=match Yh guestFn_fq_poly_deg with Dec _ _ _(Seq(While _(Seq _ rest))_)=>rest|_=>panLang.Skip end.
Definition YaPD:=Seq(YxZ YaPB)YaPC.
Definition YaPE:=While(positive_guard YaPB)YaPD.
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
Import QT Qa1c.
Open Scope N_scope.
Import asm.
Import Qa1d Qa1e QN Qa1g Qj4 Qa1y Qa20 Qa1a Qa21 Qa1z.
Definition YaPF {F} (s:state 64 F)a b:=YpC s u_key a/\ YpC s v_key b/\ YNI s x1_key/\ YNI s x2_key/\ YNI s(strlit "m").
Lemma YaPG {F} (s t:state 64 F)k n:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YpC s k n ->YpC t k n.
Proof. intros Eq(v&V&N);exists v;rewrite Eq;auto. Qed.
Lemma YaPH {F} (s t:state 64 F)k:FLOOKUP(locals t)k=FLOOKUP(locals s)k ->YNI s k ->YNI t k.
Proof. intros Eq(a&b&c&d&H);exists a,b,c,d;unfold Yi0;rewrite Eq;exact H. Qed.
Lemma YaPI {F} (s t:state 64 F)a b: (forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YaPF s a b ->YaPF t a b.
Proof.
intros Loc(U&V&X&Y&M);repeat split;first[eapply YaPG;[apply Loc;discriminate|eassumption]|eapply YaPH;[apply Loc;discriminate|eassumption]].
Qed.
Definition YaPJ:prog 64:=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0))) (YaP9 u_key v_key x1_key x2_key) (YaP9 v_key u_key x2_key x1_key).
Lemma YaPK:YaOv=DecCall(strlit "ult")One(strlit "u256_lt") [Var Local u_key;Var Local v_key]YaPJ.
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YaPL {F} (s t:state 64 F)a b:code s=Yi ->YaPF s a b ->N.odd a=true ->N.odd b=true ->evaluate(YaOv,s)=(None,t) ->exists i j,YaPF t i j/\ YaLJ i j<YaLJ a b.
Proof.
intros Code I Oa Ob E;rewrite YaPK in E.
destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&w&u&last&A&L&C&Branch&End).
destruct I as(U&V&X&Y&M).
pose proof(@YaP7 F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YSy(a<?b))) (set_locals(locals s)u))in*.
assert(Mid:YaPF entry a b).
{ eapply(YaPI s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,YaPF last n m ->YaPF t n m).
{ intros n m;apply YaPI;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' &V' &X' &Y' &M').
unfold YaPJ in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YSy(a<?b))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YSy ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YaPA entry last v_key u_key x2_key x1_key b a ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+eapply YaPG;[apply Keep;discriminate|exact U'].
+exact New.
+eapply YaPH;[apply Keep;discriminate|exact X'].
+exact Coeff.
+eapply YaPH;[apply Keep;discriminate|exact M'].
+unfold YaLJ;apply N.add_lt_mono_l,YaLL;assumption||lia.
- apply N.ltb_ge in Ord.
destruct(YaPA entry last u_key v_key x1_key x2_key a b ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+exact New.
+eapply YaPG;[apply Keep;discriminate|exact V'].
+exact Coeff.
+eapply YaPH;[apply Keep;discriminate|exact Y'].
+eapply YaPH;[apply Keep;discriminate|exact M'].
+unfold YaLJ;apply N.add_lt_mono_r,YaLL;assumption.
Qed.
End Qa23.
Module QgB.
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
Import Qa1d Qa1e QN QQ Qft Qa1g Qj4 Qa1y Qa20 Qa1a Qa21 Qa1z Qa23 Qap Qbt Qb4 QO8 Qa1c.
Local Opaque evaluate Yi.
Lemma Yqr {F} (s t:state 64 F)p q:evaluate(Seq p q,s)=(None,t) ->exists mid,evaluate(p,s)=(None,mid) /\ evaluate(q,mid)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]mid];[discriminate|intro E;exists mid;auto].
Qed.
Lemma YaPM {F} key aux(s t:state 64 F)a:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yi ->YpC s key a ->YNI s aux ->YNI s(strlit "m") ->evaluate(YaLw key aux,s)=(None,t) ->exists n,YpC t key n/\ N.odd n=true/\ YaLI n<=YaLI a/\ YNI t aux/\ other_locals key aux s t.
Proof.
intros K D M Code(val&A&i&j&k&l& -> & <-)X Mod E.
destruct(YaOr key aux s t i j k l K D M Code A X Mod E)as(z0&z1&z2&z3&Z&Step&Xt&Keep).
destruct(YaOq _ _ Step)as[P[Odd Bound]].
exists(limbs_value[z0;z1;z2;z3]);split;[|auto].
exists(quad z0 z1 z2 z3);split;[exact Z|];exists z0,z1,z2,z3;auto.
Qed.
Theorem YaPN {F} (s t:state 64 F)a b:code s=Yi ->YaPF s a b ->evaluate(YaOs,s)=(None,t) ->exists i j,YaPF t i j/\ YaLJ i j<YaLJ a b.
Proof.
intros Code(U&V&X&Y&M)E;rewrite YaOw in E.
destruct(Yqr _ _ _ _ E)as(st&Fst&E1);rewrite(YaOx YaOt eq_refl s st Fst)in E1.
destruct(Yqr _ _ _ _ E1)as(st2&Snd&E2);rewrite(YaOx YaOu eq_refl s st2 Snd)in E2.
destruct(Yqr _ _ _ _ E2)as(mid&Uloop&E3).
destruct(Yqr _ _ _ _ E3)as(last&Vloop&Tail).
destruct(YaPM u_key x1_key s mid a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code U X M Uloop)as(i&Ui&Oi&Li&Xm&Keep).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:YpC mid v_key b)by(eapply YaPG;[apply Keep;discriminate|exact V]).
assert(Ym:YNI mid x2_key)by(eapply YaPH;[apply Keep;discriminate|exact Y]).
assert(Mm:YNI mid(strlit "m"))by(eapply YaPH;[apply Keep;discriminate|exact M]).
destruct(YaPM v_key x2_key mid last b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Cm Vm Ym Mm Vloop)as(j&Vj&Oj&Lj&Yt&Keep2).
assert(I:YaPF last i j).
{ repeat split;try assumption;first[eapply YaPG;[apply Keep2;discriminate|eassumption]|eapply YaPH;[apply Keep2;discriminate|eassumption]]. }
destruct(YaPL last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)as(n&m&Out&Less);exists n,m;split;[exact Out|unfold YaLJ in*;lia].
Qed.
Definition YaPO:=While(panLang.Const(n2w 1))YaOs.
Definition YaPP {F} (s:state 64 F)n:=mapped s/\ exists a b,YaPF s a b/\ n=1+YaLJ a b.
Lemma YaPQ {F} (s:state 64 F)key n:YpC s key n ->YNI s key.
Proof. intros(v&H&a&b&c&d& -> &N);exists a,b,c,d;exact H. Qed.
Lemma YaPR {F} (s:state 64 F)key n:YpC s key n ->n<2^256.
Proof. intros(v&H&a&b&c&d& -> & <-);exact(YaLY[a;b;c;d]). Qed.
Import QkH.
Lemma YaPS {F} a b: (forall s t:state 64 F,evaluate(a,s)<>(Some panSem.Continue,t)) -> (forall s t:state 64 F,evaluate(b,s)<>(Some panSem.Continue,t)) ->forall s t:state 64 F,evaluate(Seq a b,s)<>(Some panSem.Continue,t).
Proof.
intros A B s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]mid]eqn:R;[injection E as -> ->;exact(A _ _ R)|exact(B _ _ E)].
Qed.
Lemma YaPT {F} p:guard_returns p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;try discriminate;intros H st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]|vs|nm vs]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(eval st e);try discriminate E;destruct(_<=?_);discriminate E.
Qed.
Lemma YaPU {F} :forall s t:state 64 F,evaluate(YaOs,s)<>(Some panSem.Continue,t).
Proof.
rewrite YaOw;repeat apply YaPS;first[apply YaPT;reflexivity|apply YaIR|apply YE5;reflexivity].
Qed.
Lemma YaPV {F} price:YaP1=Some price ->forall(s:state 64 F)n,YaPP s n ->Ybr s YaPO(YE YaPO+(YE YaPO+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(Yn7 YE _ _(@YaPP F)price); [|exact I|exact E|exact nt|exact W].
intros st m g z u(M&a&b&Inv& ->)G NZ Clock Run ok.
split.
- destruct Inv as(U&V&X&Y&Mod).
intro j;exact(@YaP3 F price Q(dec_clock st)M(YaPQ _ _ _ U) (YaPQ _ _ _ V)X Y Mod z u _ Run ok).
- destruct z as[z|].
+destruct z;try lia;exfalso;exact(YaPU _ _ Run).
+destruct(YaPN(dec_clock st)u _ _(proj1 M)Inv Run)as(i&j&Next&Less).
exists(1+YaLJ i j);split;[lia|];split;[exact(YI _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition YaPW:=option_map(fun p=>let g:=YE YaPO in g+(g+p)*1023)YaP1.
Theorem YaPX {F} n:YaPW=Some n ->forall(s:state 64 F)a b,mapped s ->YaPF s a b ->Ybr s YaPO n.
Proof.
intros Q s a b M I r t k E nt W;unfold YaPW in Q.
destruct YaP1 as[p|]eqn:P;[|discriminate Q];injection Q as<-.
assert(Inv:YaPP s(1+YaLJ a b))by(split;[exact M|exists a,b;auto]).
pose proof(@YaPV F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YaLM 256 a b ltac:(lia) (YaPR _ _ _ U) (YaPR _ _ _ V))as Cap.
set(g:=YE YaPO)in*;change(YaLJ a b<=1022)in Cap.
change(k<=g+(g+p)*1023);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QgB.
Module Qh0.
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
Import Qa1d Qa1e QN QQ Qft Qj4 Qa1y Qa20 Qa1a Qa1z Qa23 Qap Qb4 Qa1c.
Local Opaque evaluate Yi.
Import QgB Qaz QbZ Qbf QbQ QpF.
Lemma YaPY {F} (s:state 64 F)key shape fn es tail a b:mapped s -> (forall args p ls sh,extra.OPT_MMAP(eval s)es=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->let entry:=set_locals ls(dec_clock s)in Qb4.Ybr entry p a/\ forall ret u,evaluate(p,entry)=(Some(panSem.Return ret),u) ->Qb4.Ybr(set_var key ret(set_locals(locals s)u))tail b) ->Qb4.Ybr s(DecCall key shape fn es tail) (YE(DecCall key shape fn es tail)+(a+b)).
Proof.
intros M step r t k E ok W;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|];rewrite ?fix_clock_evaluate in E.
destruct(step _ _ _ _ eq_refl L)as[Pay Cont].
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[out u]eqn:B.
assert(nt:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE p entry)as[j J];rewrite J in W.
pose proof(Pay _ _ _ B nt J)as H;destruct out as[out|];try destruct out;cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?st]=>destruct(YaB YE tail st)as[h Z];rewrite Z in W;destruct(evaluate(tail,st))as[res last]eqn:T;injection E as<- _;pose proof(Cont _ _ eq_refl res last h T ok Z)end;injection W as<-;lia.
Qed.
Import Qa0Y.
Definition inverse_body:=Yh guestFn_modinv_bin.
Definition YaPZ:=match inverse_body with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition zero_test:=seq_head YaPZ.
Definition YaPa:=seq_tail 1 YaPZ.
Definition YaPb:=seq_tail 1(drop_declarations YaPa).
Definition YaPc:=Yh guestFn_u256_is_zero.
Definition YaPd:=match Ydp(YaN inverse_table)YaPc,Ydp(YaN inverse_table)zero_test,YaPW,Ydp(YaN inverse_table)YaPb with|Some a,Some b,Some c,Some d=>Some(YE inverse_body+(a+(1+(b+declaration_work YaPa(1+(c+d))))))|_,_,_,_=>None end.
Lemma YFP(v0:v 64) :shape_of v0=Yht ->YaMO v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro Sh.
destruct vs as[|a vs];[discriminate Sh|];destruct vs as[|b vs];[discriminate Sh|];destruct vs as[|c vs];[discriminate Sh|];destruct vs as[|d vs];[discriminate Sh|];destruct vs;[|discriminate Sh].
destruct a as[[a]| | ],b as[[b]| | ],c as[[c]| | ],d as[[d]| | ];try discriminate Sh.
exists a,b,c,d;reflexivity.
Qed.
Lemma YaPe {F} key sh e p(s:state 64 F)n: (forall v,eval s e=Some v ->shape_of v=sh ->Qb4.Ybr(set_var key v s)p n) ->Qb4.Ybr s(Dec key sh e p) ((1+operand_steps e)+n).
Proof.
intros step r t k E ok W;rewrite YaR in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:S|];try solve[injection W as<-;cbn[YE];lia].
apply bool_decide_spec in S.
destruct(YaB YE p(set_var key v s))as[h H].
rewrite<-YaR in W;change(YiK(YE(Dec key sh e p)) (source_work YE p(set_var key v s))=Some k)in W;rewrite H in W.
destruct(evaluate(p,set_locals(locals s|+ (key,v))s))as[res u]eqn:R;injection E as<- _.
pose proof(step v eq_refl(eq_sym S)res u h R ok H);injection W as<-;apply N.add_le_mono_l;assumption.
all:injection W as<-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
Fixpoint checked_declarations {F} (s:state 64 F) (p:prog 64) (P:state 64 F->Prop) :=match p with Dec key sh e tail=>forall v,eval s e=Some v ->shape_of v=sh ->checked_declarations(set_var key v s)tail P|_=>P s end.
Lemma checked_prefix {F} p(s:state 64 F)n:checked_declarations s p(fun u=>Qb4.Ybr u(drop_declarations p)n) ->Qb4.Ybr s p(declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun h=>h).
cbn[checked_declarations drop_declarations declaration_work];intro H;apply YaPe;intros v E Sh;apply(IH p _(H v E Sh)).
Qed.
Lemma YaPf {F} (s:state 64 F) (P:state 64 F->Prop) :mapped s -> (forall u a b,mapped u ->YaPF u a b ->P u) ->checked_declarations s YaPa P.
Proof.
intros M use;cbn[YaPa seq_tail YaPZ inverse_body Yh guestFn_modinv_bin body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(YFP v Sv)as(a&b&c&d& ->).
destruct(YFP w Sw)as(e&f&g&h& ->).
cbn[eval set_var set_locals locals]in Bw;rewrite FLOOKUP_UPDATE in Bw.
change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in Bw.
injection Iv as<-;injection Jv as<-.
apply(use _(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));[exact M|].
repeat split.
- exists(quad a b c d);split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists a,b,c,d;auto].
- exists(quad e f g h);split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exists e,f,g,h;auto].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0);unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists e,f,g,h;unfold Yi0;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Bw.
Qed.
Lemma YaPg {F} price:YaPd=Some price ->forall(s:state 64 F),mapped s ->Qb4.Ybr s inverse_body price.
Proof.
intros Q s M;unfold YaPd in Q.
destruct(Ydp _ YaPc)as[a|]eqn:Z;[|discriminate Q].
destruct(Ydp _ zero_test)as[b|]eqn:T;[|discriminate Q].
destruct YaPW as[c|]eqn:Loop;[|discriminate Q].
destruct(Ydp _ YaPb)as[d|]eqn:D;[|discriminate Q].
injection Q as<-;apply(YaPY s(strlit "az")One(strlit "u256_is_zero") [Var Local(strlit "a")]YaPZ a(1+(b+declaration_work YaPa(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Yht)],(YaPc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split.
- intros r t k;exact(@Yeg F _ YaOz _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YI _ entry u _ E M).
change(Qb4.Ybr st(Seq zero_test YaPa) (1+(b+declaration_work YaPa(1+(c+d))))).
apply Yr7;[intros r t k;exact(@Yeg F _ YaOz _ _ T st r t k Mu)|].
intros v Test;rewrite(YaOx zero_test eq_refl st v Test).
apply checked_prefix;apply YaPf;[exact Mu|].
intros mid n m Mm I;change(Qb4.Ybr mid(Seq YaPO YaPb) (1+(c+d))).
apply Yr7;[exact(@YaPX F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Yeg F _ YaOz _ _ D last r t k(YI _ _ _ _ R Mm)).
Qed.
Example checked_modinv:YaPd=Some 96947719.
Proof. vm_compute;reflexivity. Qed.
Import Qpn.
Definition YaPh:=96947719.
Definition YaPi(m:QbR.YoJ) :=m|+ (strlit "modinv_bin",YaPh).
Lemma YaPj {F} m: @Yds F(YaN m) -> @Yds F(YaN(YaPi m)).
Proof.
intro Env;assert(Decl:FLOOKUP Yi(strlit "modinv_bin")=Some([(strlit "a",Yht);(strlit "m",Yht)],(inverse_body,Yht)))by(vm_compute;reflexivity).
apply(Ylu _ _ _ _ _ _ Env Decl).
intros s r t k M;exact(@YaPg F YaPh checked_modinv s M r t k).
Qed.
End Qh0.
Module QlO.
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
Import QT QU QJ1 QBL Qj4 QN.
Local Opaque evaluate.
Open Scope N_scope.
Import Qa22 Qa1L QQ Qbf Qap Qaz Qb4 QcW Qbt Qh0 Qmv QqJ.
Import SourceSemantics.
Definition zero_bytes:=Yh guestFn_is_zero_bytes.
Definition after_zero:=match YaPC with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Definition Yta(_:mlstring):option N:=None.
Lemma Yvz {F}:@Yds F Yta.
Proof. intros f a p sh n L H;discriminate H. Qed.
Local Opaque Yi.
Lemma YaPk {F} (s:state 64 F)w:mapped s ->Ya s(strlit "n")w ->Qb4.Ybr s zero_bytes(9+32*w2n w).
Proof.
intros M H r t k E ok W.
pose proof(@YaId F 32 Yta Yvz zero_bytes 9 eq_refl eq_refl s r t k M E ok W)as Cost.
pose proof(Ya0Q s w H)as Iter;change(clock s<=w2n w+clock(snd(evaluate(zero_bytes,s))))in Iter;rewrite E in Iter;cbn in Iter;lia.
Qed.
Lemma YaPl {F}:@Yb7 F YE YaPC(7+(1033+6)).
Proof.
intros s r t k M;unfold YaPC;cbn[Yh guestFn_fq_poly_deg body].
refine(YaPY s _ _ _ _ _ 1033 6 M _ r t k).
intros args p ls sh A L entry.
cbn[extra.OPT_MMAP]in A;destruct(eval s(Op Add _))as[ptr|]eqn:Ptr;[|discriminate A].
injection A as<-.
assert(D:FLOOKUP Yi(strlit "is_zero_bytes")=Some([(strlit "p",One);(strlit "n",One)],(zero_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk in L end;[|discriminate L].
injection L as<- SL<-;subst ls;split.
- apply(YaPk entry(n2w 32)M);change(FLOOKUP((FEMPTY|+ (strlit "p",ptr)) |+ (strlit "n",ValWord(n2w 32))) (strlit "n")=Some(ValWord(n2w 32)));rewrite FLOOKUP_UPDATE;reflexivity.
- intros ret u Run o z j;apply(@Yeg F Yta Yvz after_zero 6 eq_refl).
exact(YI _ entry u _ Run M).
Qed.
Lemma YaPm {F}:@Yb7 F YE YaPD 1051.
Proof.
intros s r t k M;apply(YGr(YxZ YaPB)YaPC 4(7+(1033+6))s M);[|exact YaPl].
intros o u j;exact(@Yeg F Yta Yvz(YxZ YaPB)4 eq_refl s o u j M).
Qed.
Definition YaPn:=panLang.Return(Op Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]):prog 64.
Definition YaPo n:=2+(1+((4+(4+1051)*n)+4)).
Theorem YaPp {F} (s:state 64 F)w:mapped s ->Ya s(strlit "n")w ->Qb4.Ybr s(Yh guestFn_fq_poly_deg) (YaPo(w2n w)).
Proof.
intros M Len r t k E ok W;unfold YaPo.
change(Yh guestFn_fq_poly_deg)with(Dec YaPB One(Var Local(strlit "n")) (Seq YaPE YaPn))in E,W.
refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W);intros v Init u o h;change(FLOOKUP(locals s) (strlit "n")=Some v)in Init;rewrite Len in Init;injection Init as<-.
set(entry:=set_var YaPB(ValWord w)s).
apply(YGr YaPE YaPn _ 4 entry M).
- intros res last j Run nt J;pose proof(YaKL YaPB YaPC 1051 eq_refl(@YaPm F)entry res last j M Run nt J)as Cost.
assert(I:Ya entry YaPB w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(Yxd _ _ _ _ I)in Cost;exact Cost.
- exact(@Yeg F Yta Yvz YaPn 4 eq_refl).
Qed.
End QlO.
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
Definition YaPq:list N:=[3632069959;1008765974;1752287885;2541841041;2172737629;3092268470;3778125865;811880050].
Definition Yh0:N:=List.fold_right(fun x r=>x+base32*r)0 YaPq.
Definition YaPr:N:=3834012553.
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
Definition YJb(xs:list string)i:=List.nth i xs "".
Definition YaPs x y:list(prog 64):= [assign "pr" (product32 x y);assign "L" (Op Add[reg "L";low32(reg "pr")]);assign "H" (Op Add[reg "H";high32(reg "pr")])].
Definition diagonal(col:nat) (eligible:nat->nat->bool) (term:nat->nat->list(prog 64)):=List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col&&Nat.ltb j 8&&eligible i j)%bool then term i j else[]) (List.seq 0 8).
Definition YaPt col:=diagonal col(fun _ _=>true) (fun i j=>YaPs(reg(YJb input_a i)) (reg(YJb input_b j))).
Definition YaPu col:=diagonal col(fun _ j=>negb(Nat.eqb j 0)) (fun i j=>YaPs(reg(YJb factors i)) (literal(List.nth j YaPq 0))).
Definition YaPv col:=let m:=YJb factors col in[assign "dg" (low32(reg "col"));assign m(low32(product32(reg "dg") (literal YaPr)));assign "pr" (product32(reg m) (literal 3632069959));assign "col2" (Op Add[reg "dg";low32(reg "pr")]);assign "c" (Op Add[high32(reg "col");reg "H";high32(reg "col2");high32(reg "pr")])].
Definition YaPw col:= [assign(YJb outputs(col-8)%nat) (low32(reg "col"));assign "c" (Op Add[high32(reg "col");reg "H"])].
Definition YaPx col:=YaPt col++YaPu col++ [assign "col" (Op Add[reg "L";reg "c"])] ++ (if Nat.ltb col 8 then YaPv col else YaPw col) ++ [assign "L" (literal 0);assign "H" (literal 0)].
Fixpoint assignment_tail(p:prog 64):prog 64:=match p with Seq(Assign Local _ _)tail=>assignment_tail tail|_=>p end.
Fixpoint after_inputs(p:prog 64):prog 64:=match p with Dec _ _ _ tail=>after_inputs tail|_=>p end.
Definition accumulator:=after_inputs(Yh guestFn_fq_mul).
Definition YaPy:=assignment_tail accumulator.
Theorem YaPz:accumulator=List.fold_right(@Seq 64)YaPy(List.flat_map YaPx(List.seq 0 15)).
Proof. vm_compute;reflexivity. Qed.
End Qa24.
Module Qa25.
Import Base.
Import Qa24.
Import panLang.
Open Scope N_scope.
Definition YEy x:=x mod base32.
Definition Y1K x:=x/base32.
Definition YaQ0 x:=YEy(YEy x*YaPr).
Definition YaQ1 x:=YaQ0 x*3632069959.
Lemma YaQ2 x:x=YEy x+base32*Y1K x.
Proof. unfold YEy,Y1K;pose proof(N.div_mod x base32 ltac:(discriminate));lia. Qed.
Lemma YaQ3 x:YEy x<base32.
Proof. apply N.mod_lt;discriminate. Qed.
Lemma YaQ4 x:YEy(YEy x+YEy(YaQ1 x))=0.
Proof.
unfold YEy,YaQ1,YaQ0,YEy.
set(d:=x mod base32).
rewrite(N.Div0.mul_mod_idemp_l(d*YaPr)3632069959 base32).
rewrite N.Div0.add_mod_idemp_r.
replace(d+d*YaPr*3632069959)with(d*(1+3632069959*YaPr))by ring.
rewrite(N.Div0.mul_mod d(1+3632069959*YaPr)base32).
change((1+3632069959*YaPr)mod base32)with 0;rewrite N.mul_0_r;reflexivity.
Qed.
Definition YaQ5 l h carry:=let col:=l+carry in let pr:=YaQ1 col in Y1K col+h+Y1K(YEy col+YEy pr)+Y1K pr.
Definition YaQ6 l h carry:=Y1K(l+carry)+h.
Lemma YaQ7 l h carry:l+base32*h+carry+YaQ1(l+carry)=base32*YaQ5 l h carry.
Proof.
set(col:=l+carry);pose proof(YaQ2 col);pose proof(YaQ2(YaQ1 col));pose proof(YaQ2(YEy col+YEy(YaQ1 col)))as S.
rewrite YaQ4 in S;unfold YaQ5;fold col;unfold base32 in*;lia.
Qed.
Lemma YaQ8 l h carry:l+base32*h+carry=YEy(l+carry)+base32*YaQ6 l h carry.
Proof. pose proof(YaQ2(l+carry));unfold YaQ6,base32 in*;lia. Qed.
Fixpoint column_parts(products:list N):N*N:=match products with[]=>(0,0)|p::ps=>let '(l,h):=column_parts ps in(YEy p+l,Y1K p+h)end.
Lemma YaQ9 ps:let '(l,h):=column_parts ps in List.fold_right N.add 0 ps=l+base32*h.
Proof.
induction ps as[|p ps IH];[reflexivity|];cbn[column_parts List.fold_right];destruct(column_parts ps)as[l h].
pose proof(YaQ2 p);unfold base32 in*;lia.
Qed.
Lemma YaQA ps:List.Forall(fun x=>x<base32*base32)ps ->let '(l,h):=column_parts ps in let n:=N.of_nat(List.length ps)in l<=n*(base32-1) /\ h<=n*(base32-1).
Proof.
intro H;induction H as[|p ps P _ IH];[split;reflexivity|];cbn[column_parts List.length];destruct(column_parts ps)as[l h].
rewrite Nat2N.inj_succ;destruct IH;pose proof(YaQ3 p).
assert(Y1K p<base32)by(apply N.div_lt_upper_bound;[discriminate|exact P]).
unfold base32 in*;lia.
Qed.
  Lemma YaQB l h carry:l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->let col:=l+carry in let pr:=YaQ1 col in col<base32*base32/\ pr<base32*base32/\ YEy col+YEy pr<base32*base32/\ YaQ5 l h carry<32*base32/\ YaQ6 l h carry<32*base32.
Proof.
intros L H C col pr.
assert(P:pr<base32*base32).
{ unfold pr,YaQ1,YaQ0;pose proof(YaQ3(YEy col*YaPr));unfold base32 in*;lia. }
pose proof(YaQ3 col)as D;pose proof(YaQ3 pr)as R.
assert(Col:col<47*base32)by(unfold col,base32 in*;lia).
assert(Ch:Y1K col<47)by(apply N.div_lt_upper_bound;[discriminate|rewrite N.mul_comm;exact Col]).
assert(Ph:Y1K pr<base32)by(apply N.div_lt_upper_bound;[discriminate|exact P]).
assert(Dh:Y1K(YEy col+YEy pr)<2)by(apply N.div_lt_upper_bound;[discriminate|unfold base32 in*;lia]).
unfold YaQ5,YaQ6;fold col pr;unfold base32 in*;repeat split;lia.
Qed.
End Qa25.
Module Qa26.
Import Base.
Open Scope N_scope.
  Definition YaQC m p r:=if r<? m-p then 1 else 0.
Definition YaQD p r:=if r<? p then 0 else 1.
Lemma YaQE m p r r' carry debt:0<p ->p<m ->m<=2*p ->r<m ->r'<m ->carry<=1 ->0<debt ->r+p=r'+carry*m ->2*(debt-carry)+YaQC m p r' <2*debt+YaQC m p r.
Proof.
intros P M Half R R' C D Eqn.
destruct carry as[|[x|x|]];try lia.
- change(r+p=r'+0)in Eqn;unfold YaQC.
destruct(N.ltb_spec r(m-p)),(N.ltb_spec r' (m-p));lia.
- unfold YaQC;destruct(r<? m-p),(r' <? m-p);lia.
Qed.
Lemma YaQF m p r r' borrow excess:0<p ->p<m ->m<=2*p ->r<m ->r'<m ->borrow<=1 ->0<excess ->r+borrow*m=r'+p ->2*(excess-borrow)+YaQD p r' <2*excess+YaQD p r.
Proof.
intros P M Half R R' B E Eqn.
destruct borrow as[|[x|x|]];try lia.
- change(r+0=r'+p)in Eqn;unfold YaQD.
destruct(N.ltb_spec r p),(N.ltb_spec r' p);lia.
- unfold YaQD;destruct(r<? p),(r' <? p);lia.
Qed.
Import words.
Import string.
Import mlstring.
Import Qa1e.
Import panSem.
Import Ast.
Import Qa1b Qa1c Qa1d Qa1f QT.
Definition YaQG:list(word 64) := [n2w 18446744073709551615;n2w 4294967295;n2w 0;n2w 18446744069414584321].
Definition YaQH:=limbs_value YaQG.
Definition YVY:=2^256.
Lemma YaQI:0<YaQH/\ YaQH<YVY/\ YVY<=2*YaQH.
Proof. vm_compute;intuition congruence. Qed.
Theorem YaQJ {F} (s t:state 64 F)a b c d ret excess:let xs:=[a;b;c;d]in Yi0 s(strlit "a")xs ->Yi0 s(strlit "b")YaQG ->evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return ret),t) ->0<excess ->exists rs,ret=packed rs/\ let r:=limbs_value xs in let next:=limbs_value rs in let borrow:=if r<? YaQH then 1 else 0 in 2*(excess-borrow)+YaQD YaQH next<2*excess+YaQD YaQH r.
Proof.
intros xs A B Run E;unfold YaQG in B.
destruct(YaLi s t a b c d _ _ _ _ ret A B Run)as(rs&k&chain&out).
exists rs;split;[exact out|].
destruct(YaLZ _ _ _ _ _ chain ltac:(reflexivity))as(K&Mod&Bal).
change(limb_modulus rs=YVY)in Mod.
change(limbs_value rs+YVY*w2n k+YaQH+1=limbs_value xs+YVY+1)in Bal.
pose proof(YaLY rs)as Next;rewrite Mod in Next.
assert(Start:limbs_value xs<YVY)by exact(YaLY xs).
destruct YaQI as(P&M&Half).
apply YaQF with(m:=YVY);try assumption.
- destruct(_<? _);lia.
- destruct(N.ltb_spec(limbs_value xs)YaQH);destruct(N.eq_dec(w2n k)0)as[Z|Z];first[rewrite Z,N.mul_0_r in Bal;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Bal;lia].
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
Lemma YaQK(a b c r k:word 64) :w2n c<=1 ->word_add_carry a b c=(r,k) ->w2n k<=1/\ w2n r+radix*w2n k=w2n a+w2n b+w2n c.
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
Theorem YaQL {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3:Yi0 s(strlit "a") [a0;a1;a2;a3] ->Yi0 s(strlit "b") [b0;b1;b2;b3] ->exists r0 r1 r2 r3 k,fst(evaluate(Yh guestFn_u256_add_carry,s))=Some(panSem.Return(packed[r0;r1;r2;r3;k])) /\ w2n k<=1/\ limbs_value[a0;a1;a2;a3]+limbs_value[b0;b1;b2;b3]=limbs_value[r0;r1;r2;r3]+YVY*w2n k.
Proof.
unfold Yi0;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;split;[|destruct(YaQK a0 b0(n2w 0)r0 k0 ltac:(change(0<=1);lia)L0)as[C0 B0];destruct(YaQK _ _ _ _ _ C0 L1)as[C1 B1];destruct(YaQK _ _ _ _ _ C1 L2)as[C2 B2];destruct(YaQK _ _ _ _ _ C2 L3)as[C3 B3];split;[exact C3|change(w2n(n2w 0:word 64))with 0 in B0;cbn[limbs_value];unfold radix in*;unfold YVY;change(2^256)with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia]].
cbn[Yh guestFn_u256_add_carry body];fold YaLc.
erewrite(YaM3 _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YlV|YlV|YlV|exact L0].
erewrite(YaM3 _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YlV|YlV|YlV|exact L1].
erewrite(YaM3 _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YlV|YlV|YlV|exact L2].
erewrite(YaM3 _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YlV|YlV|YlV|exact L3].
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
Import QT Qa1c.
Open Scope N_scope.
Import Qa1d.
Local Opaque evaluate.
Import lemmas.
Import Qa1y Qj4 QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import asm.
Definition nx:=strlit "x". Definition nn:=strlit "n".
Definition YaQM k:exp 64:=panLang.Shift ast.Lsr(Var Local nx) (panLang.Const(n2w k)).
Definition YaQN k:prog 64:=If(Cmp NotEqual(YaQM k) (panLang.Const(n2w 0))) (Seq(Assign Local nn(Op Add[Var Local nn;panLang.Const(n2w k)])) (Assign Local nx(YaQM k)))panLang.Skip.
Lemma YaQO {F} (s:state 64 F)k x:k<64 ->Ya s nx x ->eval s(YaQM k)=Some(ValWord(word_lsr x k)).
Proof.
intros L X;cbn[YaQM eval];unfold Ya in X;rewrite X;change(option_map ValWord(wordLang.word_sh ast.Lsr x(w2n(n2w k:word 64)))=Some(ValWord(word_lsr x k)));unfold wordLang.word_sh;rewrite w2n_n2w.
rewrite N.mod_small by(change(k<18446744073709551616);lia).
change(dimindex 64)with 64;rewrite(proj2(N.leb_gt _ _)L),Bool.andb_false_r;reflexivity.
Qed.
Lemma YaQP {F} (s:state 64 F)key w v:Ya s key w ->is_valid_value s Local key(ValWord v)=true.
Proof. intro W;unfold is_valid_value;cbn[lookup_kvar];unfold Ya in W;rewrite W;apply bool_decide_spec;reflexivity. Qed.
Lemma YaQQ {F} (s:state 64 F)k x n:k<64 ->Ya s nx x ->Ya s nn n ->evaluate(YaQN k,s)=(None,if decide(word_lsr x k=n2w 0)then s else set_var nx(ValWord(word_lsr x k)) (set_var nn(ValWord(n+n2w k)%w)s)).
Proof.
intros L X Nn;unfold YaQN;rewrite evaluate_eqn;cbn[evaluate_body].
assert(G:eval s(Cmp NotEqual(YaQM k) (panLang.Const(n2w 0)))=Some(ValWord(if decide(word_lsr x k=n2w 0)then n2w 0 else n2w 1))).
{ cbn[eval];fold(eval s(YaQM k));rewrite(YaQO s k x L X).
cbn[word_cmp ValWord];unfold bool_decide;destruct(decide _);repeat destruct(decide _);congruence||reflexivity. }
rewrite G;destruct(decide _)as[Z|NZ];cbn[ValWord bool_decide negb];[rewrite evaluate_eqn;reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _));cbn[evaluate_body eval extra.OPT_MMAP];unfold Ya in Nn;rewrite Nn.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
change(match(if is_valid_value s Local nn(ValWord(n+(n2w k+n2w 0))%w)then(None,set_var nn(ValWord(n+(n2w k+n2w 0))%w)s)else(Some(@Error 64),s))with(None,u)=>evaluate(Assign Local nx(YaQM k),u)|(r,u)=>(r,u)end=(None,set_var nx(ValWord(word_lsr x k)) (set_var nn(ValWord(n+n2w k)%w)s))).
rewrite(proj1 WORD_ADD_0).
rewrite(YaQP s nn _ _ Nn).
set(st:=set_var nn(ValWord(n+n2w k)%w)s).
assert(X':Ya st nx x)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact X).
change(evaluate(Assign Local nx(YaQM k),st)=(None,set_var nx(ValWord(word_lsr x k))st)).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(YaQO st k x L X'),(YaQP st nx _ _ X');reflexivity.
Qed.
Definition bit_state {F} (s:state 64 F)width:=exists x n,Ya s nx x/\ Ya s nn n/\ w2n x<2^width/\ w2n n+width<=64.
Lemma YaQR {F} (s:state 64 F)k:0<k<64 ->bit_state s(k+k) ->exists t,evaluate(YaQN k,s)=(None,t) /\ bit_state t k.
Proof.
intros[P L] (x&n&X&Nn&bound&count);rewrite(YaQQ s _ _ _ L X Nn).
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
Fixpoint bit_stages(ks:list N):prog 64:=match ks with[]=>bit_return|k::rest=>Seq(YaQN k) (bit_stages rest)end.
Lemma YaQS {F} (s t:state 64 F)v:bit_state s 1 ->evaluate(bit_return,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<=64.
Proof.
intros(x&n&X&Nn&B&C)E;unfold bit_return in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;unfold Ya in X,Nn;rewrite X,Nn in E.
change((Some(panSem.Return(ValWord(n+(x+n2w 0))%w)),empty_locals s)=(Some(panSem.Return v),t))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<- _;eexists;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w;change(2^1)with 2 in B;rewrite N.mod_small;[lia|change(w2n n+w2n x<18446744073709551616);lia].
Qed.
Lemma YaQT {F} (s t:state 64 F)v k ks:0<k<64 ->bit_state s(k+k) ->evaluate(bit_stages(k::ks),s)=(Some(panSem.Return v),t) ->exists u,bit_state u k/\ evaluate(bit_stages ks,u)=(Some(panSem.Return v),t).
Proof.
intros R S E;destruct(YaQR s k R S)as(u&Step&Post);cbn[bit_stages]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Step in E;eauto.
Qed.
Lemma YaQU {F} (s t:state 64 F)x v:Ya s nx x ->evaluate(Yh guestFn_bit_length64,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<=64.
Proof.
intros X;change(Yh guestFn_bit_length64)with(Dec nn One(panLang.Const(n2w 0)) (bit_stages[32;16;8;4;2;1])).
rewrite evaluate_eqn;cbn[evaluate_body eval];cbn iota.
set(start:=set_var nn(ValWord(n2w 0))s).
match goal with|- context[bool_decide ?P]=>assert(V:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite V end.
change(set_locals(locals s|+ (nn,ValWord(n2w 0)))s)with start.
destruct(evaluate(bit_stages[32;16;8;4;2;1],start))as[r endst]eqn:E.
change((r,set_locals(res_var(locals endst) (nn,FLOOKUP(locals s)nn))endst)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<=64);intros[= ->_].
assert(S:bit_state start 64).
{ exists x,(n2w 0);unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;[exact X|exact(w2n_lt x)|reflexivity]. }
let H:=fresh "stages" in rename E into H;do 6(lazymatch type of H with evaluate(bit_stages(?k::?ks),?st)=_=>let u:=fresh "st" in let V:=fresh "bounds" in let R:=fresh "rest" in destruct(YaQT st endst v k ks ltac:(lia)S H)as(u&V&R);clear S H;rename V into S,R into H end);exact(YaQS _ _ _ S H).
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
Definition YrU {F} (s:state 64 F)key n:=Ya s(strlit key) (n2w n).
Definition Y00 {F} key n(s:state 64 F):=set_var(strlit key) (ValWord(n2w n))s.
Lemma YaQV {F} k n(s:state 64 F):YrU(Y00 k n s)k n.
Proof. unfold YrU,Y00,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaQW {F} k j m n(s:state 64 F):strlit k<>strlit j ->YrU s j m ->YrU(Y00 k n s)j m.
Proof. unfold YrU,Y00,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YaQX {F} (s:state 64 F)key e old n tail:YrU s key old ->eval s e=Some(ValWord(n2w n)) ->evaluate(Seq(assign key e)tail,s)=evaluate(tail,Y00 key n s).
Proof.
intros V E;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(assign _ _));cbn[assign evaluate_body].
rewrite E,(YaQP s _ _ _ V);reflexivity.
Qed.
Lemma YaQY n:n<base32*base32 ->w2n(n2w n:word 64)=n.
Proof. intros H;rewrite w2n_n2w;apply N.mod_small,H. Qed.
Lemma YaQZ {F} (s:state 64 F)x y a b:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->a<base32*base32 ->b<base32*base32 ->eval s(product32 x y)=Some(ValWord(n2w(a*b))).
Proof. intros X Y A B;cbn[product32 eval extra.OPT_MMAP];rewrite X,Y;change(Some(ValWord(word_mul(n2w a:word 64) (n2w b)))=Some(ValWord(n2w(a*b))));unfold word_mul;rewrite !YaQY by assumption;reflexivity. Qed.
Lemma sum_value {F} (s:state 64 F)x y a b:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->a<base32*base32 ->b<base32*base32 ->eval s(Op Add[x;y])=Some(ValWord(n2w(a+b))).
Proof. intros X Y A B;cbn[eval extra.OPT_MMAP];rewrite X,Y;change(Some(ValWord((n2w a:word 64)+(n2w b+n2w 0))%w)=Some(ValWord(n2w(a+b))));rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite !YaQY by assumption;reflexivity. Qed.
Lemma YaQa {F} (s:state 64 F)e n:eval s e=Some(ValWord(n2w n)) ->n<base32*base32 ->eval s(low32 e)=Some(ValWord(n2w(YEy n))).
Proof.
intros E Fits;cbn[low32 literal eval extra.OPT_MMAP];rewrite E;change(Some(ValWord(word_and(n2w n:word 64) (n2w 4294967295)))=Some(ValWord(n2w(YEy n)))).
unfold word_and;rewrite(YaQY n Fits);change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma high_value {F} (s:state 64 F)e n:eval s e=Some(ValWord(n2w n)) ->n<base32*base32 ->eval s(high32 e)=Some(ValWord(n2w(Y1K n))).
Proof.
intros E Fits;cbn[high32 literal eval];rewrite E;change(Some(ValWord(word_lsr(n2w n:word 64)32))=Some(ValWord(n2w(Y1K n)))).
f_equal;f_equal;apply word_eq_w2n;rewrite w2n_lsr,(YaQY n Fits);rewrite YaQY;[reflexivity|unfold Y1K;apply N.div_lt_upper_bound;[discriminate|unfold base32 in*;lia]].
Qed.
Definition YaQb {F} (s:state 64 F)p l h:=Y00 "H" (h+Y1K p) (Y00 "L" (l+YEy p) (Y00 "pr" p s)).
Theorem YaQc {F} (s:state 64 F)x y a b old l h tail:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->a<base32 ->b<base32 ->l<base32*base32 ->h<base32*base32 ->YrU s "pr" old ->YrU s "L" l ->YrU s "H" h ->evaluate(List.fold_right(@Seq 64)tail(YaPs x y),s)=evaluate(tail,YaQb s(a*b)l h).
Proof.
intros X Y A B L H P Lv Hv.
assert(Fits:a*b<base32*base32)by(apply N.mul_lt_mono;assumption).
assert(Low:YEy(a*b)<base32*base32)by(pose proof(YaQ3(a*b));unfold base32 in*;lia).
assert(High:Y1K(a*b)<base32*base32)by(assert(Y1K(a*b)<base32)by(apply N.div_lt_upper_bound;[discriminate|exact Fits]);unfold base32 in*;lia).
cbn[YaPs List.fold_right];rewrite(YaQX _ _ _ _ _ _ P(YaQZ _ _ _ _ _ X Y ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia))).
set(s1:=Y00 "pr" (a*b)s).
assert(L1:YrU s1 "L" l)by(apply YaQW;[discriminate|exact Lv]).
rewrite(YaQX _ _ _ _ _ _ L1(sum_value s1(reg "L")_ l _ L1(YaQa s1(reg "pr")_(YaQV _ _ _)Fits)L Low)).
set(s2:=Y00 "L" (l+YEy(a*b))s1).
assert(H2:YrU s2 "H" h)by(apply YaQW;[discriminate|apply YaQW;[discriminate|exact Hv]]).
assert(P2:YrU s2 "pr" (a*b))by(apply YaQW;[discriminate|apply YaQV]).
rewrite(YaQX _ _ _ _ _ _ H2(sum_value s2(reg "H")_ h _ H2(high_value s2(reg "pr")_ P2 Fits)H High));reflexivity.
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
Import Qa24 Qa25.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29.
Lemma YaQd {F} (s:state 64 F)x y z t a b c d:eval s x=Some(ValWord(n2w a)) ->eval s y=Some(ValWord(n2w b)) ->eval s z=Some(ValWord(n2w c)) ->eval s t=Some(ValWord(n2w d)) ->eval s(Op Add[x;y;z;t])=Some(ValWord(n2w(a+b+c+d))).
Proof.
intros X Y Z T;cbn[eval extra.OPT_MMAP];rewrite X,Y,Z,T.
change(Some(ValWord((n2w a:word 64)+(n2w b+(n2w c+(n2w d+n2w 0))))%w)=Some(ValWord(n2w(a+b+c+d)))).
rewrite(proj1 WORD_ADD_0),!word_add_n2w;replace(a+(b+(c+d)))with(a+b+c+d)by lia;reflexivity.
Qed.
Definition YaQe {F} (s:state 64 F)factor l h carry:=let col:=l+carry in let dg:=YEy col in let f:=YaQ0 col in let pr:=YaQ1 col in Y00 "c" (YaQ5 l h carry) (Y00 "col2" (dg+YEy pr) (Y00 "pr" pr(Y00 factor f(Y00 "dg" dg s)))).
Definition YaQf:=["pr";"L";"H";"col";"col2";"dg";"c"].
Definition YaQg key:=forall j,List.In j YaQf ->strlit key<>strlit j.
Lemma YaQh k:(k<8)%nat ->YaQg(YJb factors k).
Proof.
intros Bound;do 8(destruct k as[|k];[unfold YaQg,YaQf;cbn[List.In];intros j H;repeat destruct H as[<-|H];discriminate||contradiction|]);lia.
Qed.
Lemma YaQi k:(8<=k<15)%nat ->YaQg(YJb outputs(k-8)).
Proof.
intros Bound;assert(D:(k-8<7)%nat)by lia;generalize(k-8)%nat D;intros n Nn;do 7(destruct n as[|n];[unfold YaQg,YaQf;cbn[List.In];intros j H;repeat destruct H as[<-|H];discriminate||contradiction|]);lia.
Qed.
Ltac other_key Sep:=first[discriminate|apply Sep;unfold YaQf;cbn[List.In];tauto|apply not_eq_sym;apply Sep;unfold YaQf;cbn[List.In];tauto].
Ltac slot Sep:=first[assumption|apply YaQV|apply YaQW;[other_key Sep|slot Sep]].
Theorem YaQj {F} (s:state 64 F)k l h carry oldf oldp oldd old2 tail: (k<8)%nat ->l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->YrU s "col" (l+carry) ->YrU s "H" h ->YrU s "c" carry ->YrU s "pr" oldp ->YrU s "dg" oldd ->YrU s "col2" old2 ->YrU s(YJb factors k)oldf ->evaluate(List.fold_right(@Seq 64)tail(YaPv k),s)=evaluate(tail,YaQe s(YJb factors k)l h carry).
Proof.
intros K L H C Col HH CC Pr Dg Col2 Factor;pose proof(YaQh k K)as Sep.
set(f:=YJb factors k)in*;set(n:=l+carry)in*.
destruct(YaQB l h carry L H C)as(Fits&Pfit&Sfit&Cout&_).
fold n in Fits,Pfit,Sfit.
assert(DF:YEy n*YaPr<base32*base32)by(apply N.mul_lt_mono;[apply YaQ3|vm_compute;reflexivity]).
assert(Lo:forall x,YEy x<base32*base32)by(intro x;pose proof(YaQ3 x);unfold base32 in*;lia).
cbn[YaPv List.fold_right];fold f.
rewrite(YaQX _ _ _ _ _ _ Dg(YaQa s(reg "col")n Col Fits)).
set(s1:=Y00 "dg" (YEy n)s).
assert(F1:YrU s1 f oldf)by(unfold s1;slot Sep).
rewrite(YaQX _ _ _ _ _ _ F1(YaQa s1 _ _(YaQZ s1(reg "dg") (literal YaPr)_ _(YaQV _ _ _)eq_refl(Lo n)ltac:(vm_compute;reflexivity))DF)).
change(YEy(YEy n*YaPr))with(YaQ0 n).
set(s2:=Y00 f(YaQ0 n)s1).
assert(P2:YrU s2 "pr" oldp)by(unfold s2,s1;slot Sep).
rewrite(YaQX _ _ _ _ _ _ P2(YaQZ s2(reg f) (literal 3632069959)_ _(YaQV _ _ _)eq_refl(Lo _)ltac:(vm_compute;reflexivity))).
change(YaQ0 n*3632069959)with(YaQ1 n).
set(s3:=Y00 "pr" (YaQ1 n)s2).
assert(D3:YrU s3 "dg" (YEy n))by(unfold s3,s2,s1;slot Sep).
assert(S3:YrU s3 "col2" old2)by(unfold s3,s2,s1;slot Sep).
rewrite(YaQX _ _ _ _ _ _ S3(sum_value s3(reg "dg")_ _ _ D3(YaQa s3(reg "pr")_(YaQV _ _ _)Pfit) (Lo _) (Lo _))).
set(s4:=Y00 "col2" (YEy n+YEy(YaQ1 n))s3).
assert(N4:YrU s4 "col" n)by(unfold s4,s3,s2,s1;slot Sep).
assert(H4:YrU s4 "H" h)by(unfold s4,s3,s2,s1;slot Sep).
assert(C4:YrU s4 "c" carry)by(unfold s4,s3,s2,s1;slot Sep).
assert(P4:YrU s4 "pr" (YaQ1 n))by(unfold s4,s3;slot Sep).
rewrite(YaQX _ _ _ _ _ _ C4(YaQd s4 _(reg "H")_ _ _ h _ _(high_value s4(reg "col")_ N4 Fits)H4(high_value s4(reg "col2")_(YaQV _ _ _)Sfit) (high_value s4(reg "pr")_ P4 Pfit)));reflexivity.
Qed.
Definition YaQk {F} (s:state 64 F)key l h carry:=Y00 "c" (YaQ6 l h carry) (Y00 key(YEy(l+carry))s).
Theorem YaQl {F} (s:state 64 F)k l h carry old tail: (8<=k<15)%nat ->l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->YrU s "col" (l+carry) ->YrU s "H" h ->YrU s "c" carry ->YrU s(YJb outputs(k-8))old ->evaluate(List.fold_right(@Seq 64)tail(YaPw k),s)=evaluate(tail,YaQk s(YJb outputs(k-8))l h carry).
Proof.
intros K L H C Col HH CC Old;pose proof(YaQi k K)as Sep.
set(out:=YJb outputs(k-8))in*;destruct(YaQB l h carry L H C)as(Fits&_).
cbn[YaPw List.fold_right];fold out.
rewrite(YaQX _ _ _ _ _ _ Old(YaQa s(reg "col")_ Col Fits)).
set(u:=Y00 out(YEy(l+carry))s).
assert(Cu:YrU u "c" carry)by(unfold u;slot Sep).
assert(Nu:YrU u "col" (l+carry))by(unfold u;slot Sep).
assert(Hu:YrU u "H" h)by(unfold u;slot Sep).
assert(Div:Y1K(l+carry)<base32*base32)by(apply N.div_lt_upper_bound;[discriminate|unfold base32 in*;lia]).
rewrite(YaQX _ _ _ _ _ _ Cu(sum_value u _(reg "H")_ _(high_value u(reg "col")_ Nu Fits)Hu Div ltac:(unfold base32 in*;lia)));reflexivity.
Qed.
Definition YaQm {F} (s:state 64 F):=Y00 "H" 0(Y00 "L" 0 s).
Lemma YaQn {F} (s:state 64 F)l h tail:YrU s "L" l ->YrU s "H" h ->evaluate(List.fold_right(@Seq 64)tail[assign "L" (literal 0);assign "H" (literal 0)],s)=evaluate(tail,YaQm s).
Proof.
intros L H;cbn[List.fold_right];rewrite(YaQX _ _(literal 0)_ 0 _ L eq_refl).
assert(U:YrU(Y00 "L" 0 s) "H" h)by(apply YaQW;[discriminate|exact H]).
rewrite(YaQX _ _(literal 0)_ 0 _ U eq_refl);reflexivity.
Qed.
End Qa2A.
Module Qa2B.
Import Base.
Import Qa24 Qa25.
Open Scope N_scope.
Definition Yv9(ds:list N):=List.fold_right(fun d n=>d+base32*n)0 ds.
Definition YaQo(col:nat) (eligible:nat->nat->bool) (term:nat->nat->N):=List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col&&Nat.ltb j 8&&eligible i j)%bool then[term i j]else[]) (List.seq 0 8).
Definition YaQp(a b m:list N) (col:nat) :=YaQo col(fun _ _=>true) (fun i j=>List.nth i a 0*List.nth j b 0) ++YaQo col(fun _ j=>negb(Nat.eqb j 0)) (fun i j=>List.nth i m 0*List.nth j YaPq 0).
Definition YaQq a b m col:=List.fold_right N.add 0(YaQp a b m col) + (if Nat.ltb col 8 then List.nth col m 0*3632069959 else 0).
Lemma YaQr a b m:List.length a=8%nat ->List.length b=8%nat ->List.length m=8%nat ->Yv9(List.map(YaQq a b m) (List.seq 0 15))=Yv9 a*Yv9 b+Yv9 m*Yh0.
Proof.
intros A B M.
Ltac eight ds len:=do 8(let d:=fresh "digit" in destruct ds as[|d ds];[discriminate len|]);destruct ds;[|discriminate len];clear len.
eight a A;eight b B;eight m M.
cbv[Yv9 YaQq YaQp YaQo Yh0 YaPq List.map List.nth List.seq List.flat_map List.fold_right List.app Nat.sub Nat.ltb Nat.leb Nat.eqb negb andb].
ring.
Qed.
  Inductive carry_trace:list N ->list N ->N ->N ->Prop:= |trace_done c:carry_trace[] []c c|trace_digit col digit cols digits c next final:col+c=digit+base32*next ->carry_trace cols digits next final ->carry_trace(col::cols) (digit::digits)c final.
Lemma YaQs cols ds c final:carry_trace cols ds c final ->Yv9 cols+c=Yv9 ds+base32^(N.of_nat(List.length ds))*final.
Proof.
intro H;induction H.
- cbn[Yv9 List.fold_right List.length N.of_nat N.pow];lia.
- change(col+base32*Yv9 cols+c=digit+base32*Yv9 digits+base32^N.of_nat(S(List.length digits))*final).
rewrite Nat2N.inj_succ,N.pow_succ_r';nia.
Qed.
Lemma YaQt a b m outputs final:List.length a=8%nat ->List.length b=8%nat ->List.length m=8%nat ->List.length outputs=7%nat ->carry_trace(List.map(YaQq a b m) (List.seq 0 15)) (List.repeat 0 8++outputs)0 final ->Yv9 a*Yv9 b+Yv9 m*Yh0=(base32^8)*(Yv9 outputs+base32^7*final).
Proof.
intros A B M U T;pose proof(YaQs _ _ _ _ T)as H.
rewrite(YaQr _ _ _ A B M),N.add_0_r,List.length_app,U in H.
change(Yv9 a*Yv9 b+Yv9 m*Yh0=0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*(0+base32*Yv9 outputs)))))))+base32^15*final)in H.
rewrite H;change(base32^15)with 3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290176. change(base32^8)with 115792089237316195423570985008687907853269984665640564039457584007913129639936. change(base32^7)with 26959946667150639794667015087019630673637144422540572481103610249216. change base32 with 4294967296;ring.
Qed.
Definition YaQu a b m k carry:=let '(l,h):=column_parts(YaQp a b m k)in if Nat.ltb k 8 then(YaQ0(l+carry),0,YaQ5 l h carry)else(0,YEy(l+carry),YaQ6 l h carry).
Lemma YaQv a b m k carry f d next:YaQu a b m k carry=(f,d,next) -> (Nat.ltb k 8=true ->List.nth k m 0=f) ->YaQq a b m k+carry=d+base32*next.
Proof.
unfold YaQu,YaQq;pose proof(YaQ9(YaQp a b m k))as Parts;destruct(column_parts _)as[l h];rewrite Parts.
destruct(Nat.ltb k 8)eqn:K;intros[= <- <- <-]Factor.
- rewrite(Factor eq_refl);pose proof(YaQ7 l h carry);unfold YaQ1 in H;lia.
- rewrite N.add_0_r;apply YaQ8.
Qed.
Definition YCB:=base32^8.
Definition YaQw x:=if x<? Yh0 then x else x-Yh0.
Theorem YaQx a b m u:a<Yh0 ->b<Yh0 ->m<YCB ->a*b+m*Yh0=YCB*u ->YaQw u<Yh0/\ (YCB*YaQw u)mod Yh0=(a*b)mod Yh0.
Proof.
intros A B M Eq.
assert(P:Yh0<YCB)by(vm_compute;reflexivity).
assert(U:u<2*Yh0).
{ assert(a*b<Yh0*Yh0)by(apply N.mul_lt_mono;assumption).
assert(m*Yh0<YCB*Yh0)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert(Yh0*Yh0<=YCB*Yh0)by(apply N.mul_le_mono_r;lia).
nia. }
pose proof(f_equal(fun n=>n mod Yh0)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
unfold YaQw;destruct(N.ltb_spec u Yh0)as[Lt|Ge];[auto|].
split;[lia|];replace(YCB*u)with(YCB*(u-Yh0)+YCB*Yh0)in Cong by nia.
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
Import Qa24 Qa25.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A.
Definition YaQy:=["pr";"L";"H"].
Definition YaQz {F} (s u:state 64 F):=forall name n,~List.In name YaQy ->YrU s name n ->YrU u name n.
Definition YaR0 {F} (s:state 64 F) (e:exp 64)n:=forall u,YaQz s u ->eval u e=Some(ValWord(n2w n)).
Lemma YaR1 {F} (s:state 64 F)name n:~List.In name YaQy ->YrU s name n ->YaR0 s(reg name)n.
Proof. intros Sep V u P;apply(P name n Sep V). Qed.
Lemma YaR2 {F} (s:state 64 F)p l h:YaQz s(YaQb s p l h).
Proof. intros name n Sep V;unfold YaQb;do 3(apply YaQW;[intro Eq;apply Sep;injection Eq as<-;unfold YaQy;cbn[List.In];tauto|]);exact V. Qed.
Definition YaR3 {F} (s:state 64 F) (xy:exp 64*exp 64)p:=exists a b,p=a*b/\ a<base32/\ b<base32/\ YaR0 s(fst xy)a/\ YaR0 s(snd xy)b.
Definition YaR4(terms:list(exp 64*exp 64)):=List.flat_map(fun xy=>YaPs(fst xy) (snd xy))terms.
Lemma YaR5 {F} (s u:state 64 F)terms ps:YaQz s u ->List.Forall2(YaR3 s)terms ps ->List.Forall2(YaR3 u)terms ps.
Proof.
intros P H;induction H as[|xy p terms ps(a&b& -> &A&B&X&Y)R IH];constructor;[|exact IH].
exists a,b;repeat split;try assumption.
all:intros t T;first[apply X|apply Y];intros k n Sep V;apply T;[exact Sep|apply P;assumption].
Qed.
Theorem YaR6 {F} (s:state 64 F)terms ps l h old:List.Forall2(YaR3 s)terms ps ->l+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->h+N.of_nat(List.length ps)*(base32-1)<base32*base32 ->YrU s "L" l ->YrU s "H" h ->YrU s "pr" old ->let '(dl,dh):=column_parts ps in exists u pr,YrU u "L" (l+dl) /\ YrU u "H" (h+dh) /\ YrU u "pr" pr/\ YaQz s u/\ forall tail,evaluate(List.fold_right(@Seq 64)tail(YaR4 terms),s)=evaluate(tail,u).
Proof.
revert s ps l h old;induction terms as[|[x y]terms IH];intros s ps l h old H Lcap Hcap Lv Hv Pv.
- inversion H;subst;cbn[column_parts];rewrite !N.add_0_r;exists s,old;repeat split;try assumption;try reflexivity;intros k n Sep;auto.
- inversion H as[|xy p ts rest Match M];subst.
destruct Match as(a&b& -> &A&B&X&Y).
cbn[fst snd]in X,Y.
cbn[List.length]in Lcap,Hcap;rewrite Nat2N.inj_succ in Lcap,Hcap.
assert(Fits:a*b<base32*base32)by(apply N.mul_lt_mono;assumption).
assert(LB:YEy(a*b)<base32)by apply YaQ3.
assert(HB:Y1K(a*b)<base32)by(apply N.div_lt_upper_bound;[discriminate|exact Fits]).
set(u:=YaQb s(a*b)l h);assert(P:YaQz s u)by apply YaR2.
assert(PL:YrU u "L" (l+YEy(a*b)))by(unfold u,YaQb;apply YaQW;[discriminate|apply YaQV]).
assert(PH:YrU u "H" (h+Y1K(a*b)))by apply YaQV.
assert(PP:YrU u "pr" (a*b))by(unfold u,YaQb;do 2(apply YaQW;[discriminate|]);apply YaQV).
pose proof(IH u rest(l+YEy(a*b)) (h+Y1K(a*b)) (a*b) (YaR5 s u terms rest P M)ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia)PL PH PP)as Tail.
cbn[column_parts];destruct(column_parts rest)as[dl dh];destruct Tail as(z&pr&ZL&ZH&ZP&Keep&Run).
exists z,pr;rewrite !N.add_assoc;repeat split;try assumption.
+intros key n Sep V;apply Keep;[exact Sep|apply P;assumption].
+intro tail;unfold YaR4;cbn[List.flat_map fst snd];rewrite List.fold_right_app.
rewrite(@YaQc F s x y a b old l h _(X s ltac:(intros k n Sep V;exact V)) (Y s ltac:(intros k n Sep V;exact V))A B ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia)Pv Lv Hv).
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
Import Qa24 Qa25.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A Qa2B Qa2C.
Definition YaR7 col(eligible:nat->nat->bool):=List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col&&Nat.ltb j 8&&eligible i j)%bool then[(i,j)]else[]) (List.seq 0 8).
Definition YaR8 col:=List.map(fun ij=>let '(i,j):=ij in(reg(YJb input_a i),reg(YJb input_b j))) (YaR7 col(fun _ _=>true)) ++List.map(fun ij=>let '(i,j):=ij in(reg(YJb factors i),literal(List.nth j YaPq 0))) (YaR7 col(fun _ j=>negb(Nat.eqb j 0))).
Lemma YaR9 k: (k<15)%nat ->YaPt k++YaPu k=YaR4(YaR8 k).
Proof. intros K;do 15(destruct k as[|k];[reflexivity|]);lia. Qed.
Lemma YaRA k eligible term:YaQo k eligible term=List.map(fun ij=>term(fst ij) (snd ij)) (YaR7 k eligible).
Proof.
unfold YaQo,YaR7;generalize(List.seq 0 8);intros ids;induction ids as[|i ids IH];[reflexivity|].
cbn[List.flat_map];rewrite IH;destruct(_&&_)%bool;reflexivity.
Qed.
Lemma YaRB k eligible i j:List.In(i,j) (YaR7 k eligible) -> (i<8/\ j<8/\ i+j=k)%nat/\ eligible i j=true.
Proof.
unfold YaR7;intros I;apply List.in_flat_map in I as(x&X&In);apply List.in_seq in X;cbn beta zeta in In.
destruct(Nat.leb x k&&Nat.ltb(k-x)8&&eligible x(k-x)%nat)%bool eqn:G;[|contradiction].
destruct In as[Eq|[]];injection Eq as<- <-;apply Bool.andb_true_iff in G as[G H];apply Bool.andb_true_iff in G as[G J].
apply Nat.leb_le in G;apply Nat.ltb_lt in J;split;[lia|exact H].
Qed.
Definition YaRC {F} (s:state 64 F)keys digits used:=forall i,(i<used)%nat ->YrU s(YJb keys i) (List.nth i digits 0) /\ List.nth i digits 0<base32.
Lemma YaRD k: (k<8)%nat -> ~List.In(YJb input_a k)YaQy/\ ~List.In(YJb input_b k)YaQy/\ ~List.In(YJb factors k)YaQy.
Proof.
intro K;do 8(destruct k as[|k];[vm_compute;intuition discriminate|]);lia.
Qed.
Lemma YaRE {A B C:Type} (xs:list A) (f:A->B) (g:A->C) (rel:B->C->Prop): (forall x,List.In x xs ->rel(f x) (g x)) ->List.Forall2 rel(List.map f xs) (List.map g xs).
Proof.
induction xs;intros P;constructor;[apply P;left;reflexivity|apply IHxs;intros x X;apply P;right;exact X].
Qed.
Lemma YaRF {F} (s:state 64 F)k a b m:YaRC s input_a a 8 ->YaRC s input_b b 8 ->YaRC s factors m(Nat.min k 8) ->List.Forall2(YaR3 s) (YaR8 k) (YaQp a b m k).
Proof.
intros A B M;unfold YaR8,YaQp;rewrite !YaRA;apply List.Forall2_app;apply YaRE;intros[i j]I;destruct(YaRB _ _ _ _ I)as[(Li&Lj&Sum)E];cbn[fst snd].
- destruct(A i Li)as[Ai As];destruct(B j Lj)as[Bj Bs];exists(List.nth i a 0),(List.nth j b 0);repeat split;try assumption.
+apply YaR1;[exact(proj1(YaRD i Li))|exact Ai].
+apply YaR1;[exact(proj1(proj2(YaRD j Lj)))|exact Bj].
- apply Bool.negb_true_iff,Nat.eqb_neq in E;destruct(M i ltac:(lia))as[Mi Ms].
assert(P:List.nth j YaPq 0<base32)by(do 8(destruct j as[|j];[vm_compute;reflexivity|]);lia).
exists(List.nth i m 0),(List.nth j YaPq 0);repeat split;try assumption.
+apply YaR1;[exact(proj2(proj2(YaRD i Li)))|exact Mi].
Qed.
Lemma YaRG a b m k: (k<15)%nat -> (List.length(YaQp a b m k)<=15)%nat.
Proof.
intros K;unfold YaQp;rewrite !YaRA,List.length_app,!List.length_map.
do 15(destruct k as[|k];[vm_compute;lia|]);lia.
Qed.
Theorem YaRH {F} (s:state 64 F)k a b m old: (k<15)%nat ->YaRC s input_a a 8 ->YaRC s input_b b 8 ->YaRC s factors m(Nat.min k 8) ->YrU s "L" 0 ->YrU s "H" 0 ->YrU s "pr" old ->let '(l,h):=column_parts(YaQp a b m k)in exists u pr,YrU u "L" l/\ YrU u "H" h/\ YrU u "pr" pr/\ YaQz s u/\ forall tail,evaluate(List.fold_right(@Seq 64)tail(YaPt k++YaPu k),s)=evaluate(tail,u).
Proof.
intros K A B M L H P;rewrite(YaR9 k K).
pose proof(YaRG a b m k K)as Size.
assert(Fits:0+N.of_nat(List.length(YaQp a b m k))*(base32-1)<base32*base32)by(unfold base32;lia).
exact(YaR6 s _ _ 0 0 old(YaRF s k a b m A B M)Fits Fits L H P).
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
Import Qa24 Qa25.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A Qa2B Qa2C Qa2D.
Definition YaRI k:=if Nat.ltb k 8 then YJb factors k else YJb outputs(k-8).
Definition YaRJ:=YaQf++factors++outputs.
Definition ready {F} (s:state 64 F):=forall key,List.In key YaRJ ->exists n,YrU s key n.
Lemma YaRK {F} (s:state 64 F)k n:ready s ->ready(Y00 k n s).
Proof.
intros R key I;destruct(decide(strlit k=strlit key))as[Eq|Sep].
- injection Eq as ->;exists n;apply YaQV.
- destruct(R _ I)as[v V];exists v;apply YaQW;assumption.
Qed.
Lemma ready_row {F} (s u:state 64 F)l h pr:ready s ->YaQz s u ->YrU u "L" l ->YrU u "H" h ->YrU u "pr" pr ->ready u.
Proof.
intros R P L H Pr k I;destruct(in_dec(fun a b:string=>decide(a=b))k YaQy)as[T|T].
- destruct T as[<-|[<-|[<-|[]]]];eauto.
- destruct(R k I)as[v V];exists v;exact(P k v T V).
Qed.
Lemma YaRL k: (k<15)%nat ->List.In(YaRI k)YaRJ.
Proof. intros K;do 15(destruct k as[|k];[unfold YaRI,YaRJ,YaQf,outputs,factors,YJb;cbn;tauto|]);lia. Qed.
Definition YaRM {F} (s u:state 64 F)k:=forall name n, ~List.In name YaQf ->strlit(YaRI k)<>strlit name ->YrU s name n ->YrU u name n.
Lemma YaRN {F} (s:state 64 F)ts ps:List.Forall2(YaR3 s)ts ps ->List.Forall(fun p=>p<base32*base32)ps.
Proof. intros R;induction R as[|xy p ts ps(a&b& -> &A&B&_)R IH];constructor;[apply N.mul_lt_mono;assumption|exact IH]. Qed.
Definition YaRO {F} (s u:state 64 F) (ops:list(prog 64)):=forall tail,evaluate(List.fold_right(@Seq 64)tail ops,s)=evaluate(tail,u).
Definition YaRP {F} (s u:state 64 F)k digit carry:=ready u/\ YrU u "L" 0/\ YrU u "H" 0/\ YrU u "c" carry/\ YrU u(YaRI k)digit/\ YaRM s u k.
Ltac declared:=unfold YaRJ,YaQf;cbn[List.app List.In];tauto.
Ltac preserve_named Nkey:=repeat first[assumption|apply YaQW;[first[assumption|let E:=fresh in intro E;injection E as<-;apply Nkey;unfold YaQf;cbn[List.In];tauto]|]].
Lemma YaRQ {F} (s:state 64 F)k l h carry: (k<15)%nat ->l<=15*(base32-1) ->h<=15*(base32-1) ->carry<32*base32 ->ready s ->YrU s "L" l ->YrU s "H" h ->YrU s "c" carry ->let low:=Nat.ltb k 8 in let digit:=if low then YaQ0(l+carry)else YEy(l+carry)in let next:=if low then YaQ5 l h carry else YaQ6 l h carry in exists u,YaRP s u k digit next/\ YaRO s u([assign "col" (Op Add[reg "L";reg "c"])]++ (if low then YaPv k else YaPw k)++[assign "L" (literal 0);assign "H" (literal 0)]).
Proof.
intros K L H C R Lv Hv Cv low digit next.
destruct(R "col" ltac:(declared))as[old Old].
set(mid:=Y00 "col" (l+carry)s).
assert(MC:YrU mid "col" (l+carry))by apply YaQV.
assert(MH:YrU mid "H" h)by(apply YaQW;[discriminate|exact Hv]).
assert(Mcarry:YrU mid "c" carry)by(apply YaQW;[discriminate|exact Cv]).
assert(Rm:ready mid)by(apply YaRK,R).
destruct(Rm(YaRI k) (YaRL _ K))as[o O].
unfold YaRI in O;unfold digit,next,low;destruct(Nat.ltb_spec k 8)as[Below|Above].
- assert(Case:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia).
set(f:=YJb factors k)in*;pose proof(YaQh k Below)as Sep;fold f in Sep.
destruct(Rm "pr" ltac:(declared))as[pr Pr];destruct(Rm "dg" ltac:(declared))as[dg Dg];destruct(Rm "col2" ltac:(declared))as[n2 S2].
set(z:=YaQe mid f l h carry);exists(YaQm z).
assert(ZL:YrU z "L" l)by(unfold z,YaQe,mid;slot Sep).
assert(ZH:YrU z "H" h)by(unfold z,YaQe,mid;slot Sep).
split.
+unfold YaRP,YaRI;rewrite Case;fold f;split;[unfold YaQm,z,YaQe;repeat apply YaRK;exact R|].
repeat split;try solve[unfold YaQm,z,YaQe;slot Sep].
intros name n Nkey Diff V;unfold YaRI in Diff;rewrite Case in Diff;fold f in Diff;unfold YaQm,z,YaQe,mid;preserve_named Nkey.
+intro tail;cbn[List.app List.fold_right];rewrite(YaQX _ _ _ _ _ _ Old(sum_value s(reg "L") (reg "c")_ _ Lv Cv ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia))).
fold mid;rewrite List.fold_right_app,(YaQj mid k l h carry o pr dg n2 _ Below L H C MC MH Mcarry Pr Dg S2 O).
exact(YaQn z l h tail ZL ZH).
- assert(Case:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia).
set(f:=YJb outputs(k-8))in*;pose proof(YaQi k ltac:(lia))as Sep;fold f in Sep.
set(z:=YaQk mid f l h carry);exists(YaQm z).
assert(ZL:YrU z "L" l)by(unfold z,YaQk,mid;slot Sep).
assert(ZH:YrU z "H" h)by(unfold z,YaQk,mid;slot Sep).
split.
+unfold YaRP,YaRI;rewrite Case;fold f;split;[unfold YaQm,z,YaQk;repeat apply YaRK;exact R|].
repeat split;try solve[unfold YaQm,z,YaQk;slot Sep].
intros name n Nkey Diff V;unfold YaRI in Diff;rewrite Case in Diff;fold f in Diff;unfold YaQm,z,YaQk,mid;preserve_named Nkey.
+intro tail;cbn[List.app List.fold_right];rewrite(YaQX _ _ _ _ _ _ Old(sum_value s(reg "L") (reg "c")_ _ Lv Cv ltac:(unfold base32 in*;lia)ltac:(unfold base32 in*;lia))).
fold mid;rewrite List.fold_right_app,(YaQl mid k l h carry o _ ltac:(lia)L H C MC MH Mcarry O).
exact(YaQn z l h tail ZL ZH).
Qed.
Lemma YaRR name:~List.In name YaQf -> ~List.In name YaQy.
Proof. unfold YaQf,YaQy;cbn[List.In];tauto. Qed.
Theorem YaRS {F} (s:state 64 F)k a b m carry: (k<15)%nat ->YaRC s input_a a 8 ->YaRC s input_b b 8 ->YaRC s factors m(Nat.min k 8) ->ready s ->YrU s "L" 0 ->YrU s "H" 0 ->YrU s "c" carry ->carry<32*base32 ->let '(f,d,next):=YaQu a b m k carry in exists t,YaRP s t k(if Nat.ltb k 8 then f else d)next/\ next<32*base32/\ (if Nat.ltb k 8 then f else d)<base32/\ YaRO s t(YaPx k).
Proof.
intros K A B M R Lv Hv C Small;destruct(R "pr" ltac:(declared))as[old Old].
pose proof(YaRH s k a b m old K A B M Lv Hv Old)as Row.
pose proof(YaQA _(YaRN s _ _(YaRF s k a b m A B M)))as Bounds.
unfold YaQu;destruct(column_parts _)as[l h].
destruct Row as(u&pr&UL&UH&UP&Keep&Run);destruct Bounds as[L H].
pose proof(YaRG a b m k K)as Size.
assert(Lmax:l<=15*(base32-1))by(unfold base32 in*;lia).
assert(Hmax:h<=15*(base32-1))by(unfold base32 in*;lia).
assert(Cu:YrU u "c" carry)by(apply Keep;[unfold YaQy;cbn[List.In];intuition discriminate|exact C]).
destruct(YaRQ u k l h carry K Lmax Hmax Small(ready_row s u l h pr R Keep UL UH UP)UL UH Cu)as(t&Exit&End).
destruct Exit as(Ready&Lt&Ht&Ct&Digit&Frame).
destruct(YaQB l h carry Lmax Hmax Small)as(_&_&_&Lo&Hi).
assert(Both:YaRO s t(YaPx k)).
{ intro tail;unfold YaPx;rewrite List.fold_right_app,List.fold_right_app.
pose proof(Run(List.fold_right(@Seq 64)tail([assign "col" (Op Add[reg "L";reg "c"])]++(if Nat.ltb k 8 then YaPv k else YaPw k)++[assign "L" (literal 0);assign "H" (literal 0)])))as Start.
rewrite List.fold_right_app in Start;rewrite Start;apply End. }
assert(Protect:YaRM s t k)by(intros key n X Y V;apply Frame;[exact X|exact Y|apply Keep;[apply YaRR,X|exact V]]).
destruct(Nat.ltb k 8);exists t;unfold YaRP;repeat split;try assumption;apply YaQ3.
Qed.
End Qa2E.
Module Qa2F.
Import Base.
Import Qa24 Qa25 Qa2B.
Open Scope N_scope.
Fixpoint lower_columns a b(k count:nat) (prefix:list N)carry:list N*N:=match count with O=>(prefix,carry) |S more=>let '(l,h):=column_parts(YaQp a b prefix k)in lower_columns a b(S k)more(prefix++[YaQ0(l+carry)]) (YaQ5 l h carry)end.
Fixpoint upper_columns a b m(k count:nat)carry:list N*N:=match count with O=>([],carry) |S more=>let '(l,h):=column_parts(YaQp a b m k)in let '(digits,last):=upper_columns a b m(S k)more(YaQ6 l h carry)in(YEy(l+carry)::digits,last)end.
Lemma YaRT a b prefix k more:List.length prefix=k ->YaQp a b(prefix++more)k=YaQp a b prefix k.
Proof.
intro Len;unfold YaQp;f_equal;unfold YaQo.
apply List.flat_map_ext;intros i.
destruct(Nat.leb i k&&Nat.ltb(k-i)8&&negb(Nat.eqb(k-i)0))%bool eqn:Take;[|reflexivity].
apply Bool.andb_true_iff in Take as[_ P];apply Bool.negb_true_iff,Nat.eqb_neq in P.
rewrite List.app_nth1 by lia;reflexivity.
Qed.
Lemma YaRU a b count k prefix carry m final:List.length prefix=k -> (k+count<=8)%nat ->lower_columns a b k count prefix carry=(m,final) ->exists suffix,m=prefix++suffix/\ List.length suffix=count/\ List.Forall(fun x=>x<base32)suffix/\ carry_trace(List.map(YaQq a b m) (List.seq k count)) (List.repeat 0 count)carry final.
Proof.
revert k prefix carry;induction count as[|count IH];intros k prefix carry Len Bound E.
- injection E as -> ->;exists[];rewrite List.app_nil_r;repeat split;constructor.
- cbn[lower_columns]in E;destruct(column_parts(YaQp a b prefix k))as[l h]eqn:Parts.
set(f:=YaQ0(l+carry))in*.
destruct(IH(S k) (prefix++[f]) (YaQ5 l h carry)ltac:(rewrite List.length_app,Len;cbn;lia)ltac:(lia)E)as(rest&M&Size&Small&Tail).
assert(Eq:m=prefix++(f::rest))by(rewrite M,<-List.app_assoc;reflexivity).
exists(f::rest);split;[exact Eq|];split;[cbn;congruence|];split.
+constructor;[apply YaQ3|exact Small].
+cbn[List.seq List.map List.repeat];eapply trace_digit;[|exact Tail].
eapply(YaQv a b m k carry f 0(YaQ5 l h carry)).
*unfold YaQu;rewrite Eq,YaRT by exact Len;rewrite Parts.
assert(K:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia);rewrite K;reflexivity.
*intros _;rewrite Eq,List.app_nth2 by lia;replace(k-List.length prefix)%nat with O by lia;reflexivity.
Qed.
Lemma YaRV a b m count k carry ds final: (8<=k)%nat ->upper_columns a b m k count carry=(ds,final) ->List.length ds=count/\ carry_trace(List.map(YaQq a b m) (List.seq k count))ds carry final.
Proof.
revert k carry ds final;induction count as[|count IH];intros k carry ds final Bound E.
- injection E as<- <-;split;[reflexivity|constructor].
- cbn[upper_columns]in E;destruct(column_parts(YaQp a b m k))as[l h]eqn:P.
destruct(upper_columns a b m(S k)count(YaQ6 l h carry))as[tail last]eqn:T;injection E as<- <-.
destruct(IH(S k) (YaQ6 l h carry)tail last ltac:(lia)T)as[Len Trace];split;[cbn;congruence|].
cbn[List.seq List.map];eapply trace_digit;[|exact Trace].
eapply(YaQv a b m k carry 0);assert(K:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia).
+unfold YaQu;rewrite P,K;reflexivity.
+congruence.
Qed.
Lemma YaRW a b c d x y z:carry_trace a b x y ->carry_trace c d y z ->carry_trace(a++c) (b++d)x z.
Proof. intros H;induction H;intros T;[exact T|cbn;econstructor;eauto]. Qed.
Lemma YaRX ds:List.Forall(fun x=>x<base32)ds ->Yv9 ds<base32^N.of_nat(List.length ds).
Proof. intros H;induction H;[reflexivity|];change(x+base32*Yv9 l<base32^N.of_nat(S(List.length l)));rewrite Nat2N.inj_succ,N.pow_succ_r';unfold base32 in*;lia. Qed.
Definition YaRY a b:=let '(m,c):=lower_columns a b 0 8[]0 in let '(ds,last):=upper_columns a b m 8 7 c in YaQw(Yv9 ds+base32^7*last).
Theorem YaRZ a b:List.length a=8%nat ->List.length b=8%nat ->Yv9 a<Yh0 ->Yv9 b<Yh0 ->YaRY a b<Yh0/\ (YCB*YaRY a b)mod Yh0=(Yv9 a*Yv9 b)mod Yh0.
Proof.
intros A B Ra Rb;unfold YaRY.
destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U.
destruct(YaRU a b 8 0[]0 m c eq_refl ltac:(lia)L)as(suffix& -> &Size&Small&T).
destruct(YaRV a b([]++suffix)7 8 c ds last ltac:(lia)U)as[Len Trace].
apply(YaQx _ _(Yv9 suffix)_ Ra Rb).
- pose proof(YaRX _ Small)as Bound;rewrite Size in Bound;exact Bound.
- eapply(YaQt _ _ suffix _ _ A B Size Len).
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
Import Qa24 Qa25.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa29 Qa2A Qa2B Qa2D Qa2E Qa2F.
Definition produced:=factors++outputs.
Definition YaRa k:=List.firstn k produced.
Definition YaRb k:=input_a++input_b++YaRa k.
Definition YaRc k:=List.forallb(fun name=>negb(existsb(fun temp=>bool_decide(name=temp))YaQf) &&negb(bool_decide(strlit(YaRI k)=strlit name))) (YaRb k).
Lemma YaRd:List.forallb YaRc(List.seq 0 15)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaRe {F} (s u:state 64 F)k digit carry name n: (k<15)%nat ->List.In name(YaRb k) ->YaRP s u k digit carry ->YrU s name n ->YrU u name n.
Proof.
intros K I(_&_&_&_&_&Frame);apply Frame.
all:pose proof YaRd as H;apply List.forallb_forall with(x:=k)in H;[|apply List.in_seq;lia];unfold YaRc in H;apply List.forallb_forall with(x:=name)in H;[|exact I];apply Bool.andb_true_iff in H as[T D].
- intro Bad;apply Bool.negb_true_iff in T.
assert(X:existsb(fun temp=>bool_decide(name=temp))YaQf=true)by(apply List.existsb_exists;exists name;split;[exact Bad|apply bool_decide_spec;reflexivity]);congruence.
- intro Eq;apply Bool.negb_true_iff in D;apply(proj2(bool_decide_spec _))in Eq;congruence.
Qed.
Lemma name_in ks i:(i<List.length ks)%nat ->List.In(YJb ks i)ks.
Proof. intros H;apply List.nth_In,H. Qed.
Definition YaRf {F} (s:state 64 F)a b carry:=ready s/\ YrU s "L" 0/\ YrU s "H" 0/\ YrU s "c" carry/\ carry<32*base32/\ YaRC s input_a a 8/\ YaRC s input_b b 8.
Lemma YaRg {F} (s u:state 64 F)a b k digit carry old: (k<15)%nat ->YaRf s a b old ->YaRP s u k digit carry ->carry<32*base32 ->YaRf u a b carry.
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
Lemma YaRi k i: (i<k/\ i<8)%nat ->List.In(YJb factors i) (YaRb k).
Proof.
intros[Lt I];unfold YaRb;apply List.in_or_app;right;apply List.in_or_app;right.
unfold YaRa;replace(YJb factors i)with(YJb(List.firstn k produced)i).
- apply name_in;rewrite List.length_firstn;change(List.length produced)with 15%nat;lia.
- unfold YJb;rewrite YaRh by lia;unfold produced;rewrite List.app_nth1 by exact I;reflexivity.
Qed.
Lemma YaRj k i: (i<k/\ k<=15)%nat ->List.In(YJb produced i) (YaRb k).
Proof.
intros[Lt K];unfold YaRb;apply List.in_or_app;right;apply List.in_or_app;right.
unfold YaRa;replace(YJb produced i)with(YJb(List.firstn k produced)i).
- apply name_in;rewrite List.length_firstn;change(List.length produced)with 15%nat;lia.
- unfold YJb;rewrite YaRh by lia;reflexivity.
Qed.
Definition series k n:=List.flat_map YaPx(List.seq k n).
Lemma YaRk {F} (s u t:state 64 F)k n:YaRO s u(YaPx k) ->YaRO u t(series(S k)n) ->YaRO s t(series k(S n)).
Proof. intros First Rest tail;cbn[series List.seq List.flat_map];rewrite List.fold_right_app,First;apply Rest. Qed.
Lemma YaRl {F} (s u:state 64 F)ks digits used k d c:List.length digits=used ->YaRC s ks digits used -> (forall i,(i<used)%nat ->List.In(YJb ks i) (YaRb k)) ->YaRI k=YJb ks used ->YaRP s u k d c ->d<base32 -> (k<15)%nat ->YaRC u ks(digits++[d]) (S used).
Proof.
intros Len Old Names Name Exit Small K i Bound;destruct(Nat.eq_dec i used)as[->|Ne].
- rewrite List.app_nth2 by lia;replace(used-List.length digits)%nat with O by lia;cbn[List.nth].
split;[rewrite<-Name;exact(proj1(proj2(proj2(proj2(proj2 Exit)))))|exact Small].
- assert(I:(i<used)%nat)by lia;rewrite List.app_nth1 by lia;destruct(Old i I)as[V Fits];split;[eapply(YaRe s u k d c _ _ K(Names i I)Exit V)|exact Fits].
Qed.
Theorem YaRm {F} count(s:state 64 F)k a b prefix carry: (k+count<=8)%nat ->List.length prefix=k ->YaRf s a b carry ->YaRC s factors prefix k ->let '(m,c):=lower_columns a b k count prefix carry in exists u,YaRf u a b c/\ YaRC u factors m(k+count) /\ YaRO s u(series k count).
Proof.
revert s k prefix carry;induction count as[|count IH];intros s k prefix carry Limit Len Entry Digits.
- cbn[lower_columns];rewrite Nat.add_0_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as(R&L&H&C&Small&A&B).
assert(Min:Nat.min k 8=k)by lia;pose proof(YaRS s k a b prefix carry ltac:(lia)A B ltac:(rewrite Min;exact Digits)R L H C Small)as Step.
unfold YaQu in Step;cbn[lower_columns];destruct(column_parts _)as[l h].
assert(K:Nat.ltb k 8=true)by(apply Nat.ltb_lt;lia);rewrite K in Step.
destruct Step as(u&Post&Next&Fits&Run).
pose proof(YaRg s u a b k _ _ carry ltac:(lia)Entry Post Next)as Eu.
pose proof(YaRl s u factors prefix k k _ _ Len Digits ltac:(intros;apply YaRi;lia)ltac:(unfold YaRI;rewrite K;reflexivity)Post Fits ltac:(lia))as Du.
pose proof(IH u(S k) (prefix++[YaQ0(l+carry)]) (YaQ5 l h carry)ltac:(lia)ltac:(rewrite List.length_app,Len;cbn;lia)Eu Du)as Tail.
destruct(lower_columns a b(S k)count _ _)as[m last];destruct Tail as(t&Et&Dt&Rt).
exists t;split;[exact Et|];split;[replace(k+S count)%nat with(S k+count)%nat by lia;exact Dt|eapply YaRk;eassumption].
Qed.
Lemma YaRn k i: (8<=k<=15/\ i<k-8)%nat ->List.In(YJb outputs i) (YaRb k).
Proof.
intros B;replace(YJb outputs i)with(YJb produced(8+i)).
- apply YaRj;lia.
- unfold YJb,produced;rewrite List.app_nth2 by(change(8<=8+i)%nat;lia).
change(List.length factors)with 8%nat;replace(8+i-8)%nat with i by lia;reflexivity.
Qed.
Theorem YaRo {F} count(s:state 64 F)k a b m past carry: (8<=k/\ k+count<=15)%nat ->List.length past=(k-8)%nat ->YaRf s a b carry ->YaRC s factors m 8 ->YaRC s outputs past(k-8) ->let '(ds,last):=upper_columns a b m k count carry in exists u,YaRf u a b last/\ YaRC u outputs(past++ds) (k+count-8) /\ YaRO s u(series k count).
Proof.
revert s k past carry;induction count as[|count IH];intros s k past carry Limit Len Entry Factors Digits.
- cbn[upper_columns];rewrite Nat.add_0_r,List.app_nil_r;exists s;split;[exact Entry|split;[exact Digits|intro;reflexivity]].
- pose proof Entry as(R&L&H&C&Small&A&B).
assert(Min:Nat.min k 8=8%nat)by lia;pose proof(YaRS s k a b m carry ltac:(lia)A B ltac:(rewrite Min;exact Factors)R L H C Small)as Step.
unfold YaQu in Step;cbn[upper_columns];destruct(column_parts _)as[l h].
assert(K:Nat.ltb k 8=false)by(apply Nat.ltb_ge;lia);rewrite K in Step.
destruct Step as(u&Post&Next&Fits&Run).
pose proof(YaRg s u a b k _ _ carry ltac:(lia)Entry Post Next)as Eu.
assert(Fu:YaRC u factors m 8).
{ intros i I;destruct(Factors i I)as[V FitsM];split;[eapply(YaRe s u k _ _ _ _ ltac:(lia) (YaRi k i ltac:(lia))Post V)|exact FitsM]. }
pose proof(YaRl s u outputs past(k-8)k _ _ Len Digits ltac:(intros;apply YaRn;lia)ltac:(unfold YaRI;rewrite K;reflexivity)Post Fits ltac:(lia))as Du.
replace(S(k-8))with(S k-8)%nat in Du by lia.
pose proof(IH u(S k) (past++[YEy(l+carry)]) (YaQ6 l h carry)ltac:(lia)ltac:(rewrite List.length_app,Len;cbn;lia)Eu Fu Du)as Tail.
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
Import Qa24 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b.
Lemma YaRq a b ds last:List.length a=8%nat ->List.length b=8%nat ->Yv9 a<Yh0 ->Yv9 b<Yh0 ->YaRp a b=(ds,last) ->List.length ds=7%nat/\ last<base32/\ Yv9 ds+base32^7*last<2*Yh0.
Proof.
intros A B Va Vb;unfold YaRp;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YaRU a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms& -> &Len&Small&T).
destruct(YaRV a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:Yv9 a*Yv9 b+Yv9 ms*Yh0=YCB*(Yv9 ds+base32^7*last)).
{ apply YaQt;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YaRW;[exact T|exact High]. }
pose proof(YaRX _ Small)as M;rewrite Len in M;change(Yv9 ms<YCB)in M.
assert(P:2*Yh0<YCB)by(vm_compute;reflexivity).
assert(Ubound:Yv9 ds+base32^7*last<2*Yh0).
{ assert(Yv9 a*Yv9 b<Yh0*Yh0)by(apply N.mul_lt_mono;assumption).
assert(Yv9 ms*Yh0<YCB*Yh0)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
assert(Yh0*Yh0<=YCB*Yh0)by(apply N.mul_le_mono_r;lia).
nia. }
split;[exact Out|split;[|exact Ubound]].
change YCB with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
Qed.
Definition YaRr l h:=Op Or[reg l;panLang.Shift ast.Lsl(reg h) (literal 32)]:exp 64.
Definition YaRs l h:=l+h*base32.
Lemma YaRt {F} (s:state 64 F)low high a b:YrU s low a ->YrU s high b ->a<base32 ->b<base32 ->eval s(YaRr low high)=Some(ValWord(n2w(YaRs a b))).
Proof.
intros A B L H;cbn[YaRr eval reg literal extra.OPT_MMAP];unfold YrU,Ya in A,B;rewrite A,B.
change(Some(ValWord(word_or(n2w a:word 64) (word_or(word_lsl(n2w b)32) (n2w 0))))=Some(ValWord(n2w(YaRs a b)))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _))))),pack_words by(unfold base32 in*;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Definition YaRu:=panLang.RStruct[YaRr "u0" "u1";YaRr "u2" "u3";YaRr "u4" "u5";YaRr "u6" "c"].
Lemma YaRv a b:a<base32 ->b<base32 ->w2n(n2w(YaRs a b):word 64)=YaRs a b.
Proof. intros;apply YaQY;unfold YaRs,base32 in*;lia. Qed.
Theorem YaRw {F} (s:state 64 F)ds last:List.length ds=7%nat ->last<base32 ->YaRC s outputs ds 7 ->YrU s "c" last ->exists v,eval s YaRu=Some v/\ number v(Yv9 ds+base32^7*last).
Proof.
intros Len Carry Live C.
do 7(let d:=fresh "d" in destruct ds as[|d ds];[discriminate Len|]);destruct ds;[|discriminate Len].
do 1(destruct(Live 0%nat ltac:(lia))as[R0 L0];destruct(Live 1%nat ltac:(lia))as[R1 L1];destruct(Live 2%nat ltac:(lia))as[R2 L2];destruct(Live 3%nat ltac:(lia))as[R3 L3];destruct(Live 4%nat ltac:(lia))as[R4 L4];destruct(Live 5%nat ltac:(lia))as[R5 L5];destruct(Live 6%nat ltac:(lia))as[R6 L6]).
cbn[YJb outputs List.nth]in R0,R1,R2,R3,R4,R5,R6,L0,L1,L2,L3,L4,L5,L6.
pose proof(YaRt _ _ _ _ _ R0 R1 L0 L1)as E0;pose proof(YaRt _ _ _ _ _ R2 R3 L2 L3)as E1;pose proof(YaRt _ _ _ _ _ R4 R5 L4 L5)as E2;pose proof(YaRt _ _ _ _ _ R6 C L6 Carry)as E3.
unfold YaRu;cbn[eval extra.OPT_MMAP];rewrite E0,E1,E2,E3;eexists;split;[reflexivity|].
unfold number;do 4 eexists;split;[reflexivity|];cbn[limbs_value Yv9 List.fold_right];rewrite !YaRv by assumption.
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
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qa21 Qa1b Qft Qa1f QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qft Qa1z Qa27 Qa26 Qa1e Qa1d Qa1c.
Import backend_common.
Definition YaRx a b:=if a<?b then YVY+a-b else a-b.
Lemma YaRy {F} : @pair_contract F(strlit "u256_sub") (fun a b ret=>number ret(YaRx a b)).
Proof.
eapply YaP5 with(p:=Yh guestFn_u256_sub)(sh:=Yht);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct(YaLi s t a b c d e f g h ret A B E)as(rs&k&Chain&Out).
destruct(YaMR _ _ _ E)as(i&j&l&z&R).
rewrite R in Out;assert(rs=[i;j;l;z])as ->by(apply YaP6;symmetry;exact Out).
exists i,j,l,z;split;[exact R|].
destruct(YaLZ _ _ _ _ _ Chain ltac:(reflexivity))as(K&Sz&Sum).
change(limb_modulus[a;b;c;d])with YVY in Sum.
change(w2n(n2w 1:word 64))with 1 in Sum.
pose proof(YaLY[i;j;l;z])as Bound;change(limb_modulus[i;j;l;z])with YVY in Bound.
unfold YaRx;destruct(N.ltb_spec(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h]));destruct(N.eq_dec(w2n k)0)as[Zero|Non];[rewrite Zero,N.mul_0_r in Sum;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Sum;lia|rewrite Zero,N.mul_0_r in Sum;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Sum;lia].
Qed.
Lemma YaRz {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3:Yi0 s(strlit "a") [a0;a1;a2;a3] ->Yi0 s(strlit "b") [b0;b1;b2;b3] ->exists(r0 r1 r2 r3 k:word 64),fst(evaluate(Yh guestFn_u256_add,s))=Some(panSem.Return(quad r0 r1 r2 r3)) /\ limbs_value[a0;a1;a2;a3]+limbs_value[b0;b1;b2;b3]=limbs_value[r0;r1;r2;r3]+YVY*w2n k.
Proof.
unfold Yi0;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;split.
2:{ destruct(YaQK a0 b0(n2w 0)r0 k0 ltac:(change(0<=1);lia)L0)as[C0 B0];destruct(YaQK _ _ _ _ _ C0 L1)as[C1 B1];destruct(YaQK _ _ _ _ _ C1 L2)as[C2 B2];destruct(YaQK _ _ _ _ _ C2 L3)as[C3 B3];change(w2n(n2w 0:word 64))with 0 in B0;cbn[limbs_value];unfold radix in*;change YVY with 115792089237316195423570985008687907853269984665640564039457584007913129639936;lia. }
cbn[Yh guestFn_u256_add body];fold YaLc.
erewrite(YaM3 _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YlV|YlV|YlV|exact L0].
erewrite(YaM3 _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YlV|YlV|YlV|exact L1].
erewrite(YaM3 _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YlV|YlV|YlV|exact L2].
erewrite(YaM3 _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YlV|YlV|YlV|exact L3].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP YaLd set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaS0 {F} : @pair_contract F(strlit "u256_add") (fun a b ret=>number ret((a+b)mod YVY)).
Proof.
eapply YaP5 with(p:=Yh guestFn_u256_add)(sh:=Yht);[vm_compute;reflexivity|].
intros s t a b c d e f g h ret A B E.
destruct(YaRz s _ _ _ _ _ _ _ _ A B)as(i&j&l&z&k&R&Sum);rewrite E in R;injection R as ->.
exists i,j,l,z;split;[reflexivity|rewrite Sum,(N.mul_comm YVY),N.Div0.mod_add,N.mod_small;[reflexivity|exact(YaLY[i;j;l;z])]].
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
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qa21 Qa1b Qft Qa1f QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qft Qa1z Qa27 Qa26 Qa1e.
Definition YaS1 x m:=N.div2(if N.even x then x else x+m).
Lemma YaS2 a b c d k:w2n k<=1 ->limbs_value[YUe a b;YUe b c;YUe c d;YUe d k]=N.div2(limbs_value[a;b;c;d]+YVY*w2n k).
Proof.
intro K;pose proof(YaLP[a;b;c;d;k])as V.
assert(Z:w2n(word_lsr k 1)=0)by(rewrite w2n_lsr;apply N.div_small;change(w2n k<2);lia).
replace(limbs_value[a;b;c;d]+YVY*w2n k)with(limbs_value[a;b;c;d;k])by(cbn[limbs_value];unfold YVY;change(2^256)with 115792089237316195423570985008687907853269984665640564039457584007913129639936;ring).
rewrite<-V;cbn[half_limbs limbs_value];rewrite Z;ring.
Qed.
Lemma YaS3 {F} (s t:state 64 F)a b c d e f g h v:code s=Yi ->Yi0 s(strlit "x") [a;b;c;d] ->Yi0 s(strlit "m") [e;f;g;h] ->evaluate(YaMA,s)=(Some(panSem.Return v),t) ->number v(N.div2(limbs_value[a;b;c;d]+limbs_value[e;f;g;h])).
Proof.
intros C X M E;unfold YaMA in E;cbn[Yh guestFn_mod_half body]in E.
destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&ret&u&last&Args&L&Run&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;change(FLOOKUP(locals s)(strlit "x")=Some(quad a b c d))in X;change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in M;rewrite X,M in Args;injection Args as<-;change(lookup_code(code s) (strlit "u256_add_carry") [quad a b c d;quad e f g h]=Some(p,(ls,sh)))in L.
rewrite C,(YaM6(strlit "u256_add_carry") (strlit "a") (strlit "b") (Yh guestFn_u256_add_carry)YaM5 a b c d e f g h ltac:(discriminate)YaMB)in L;injection L as<- <- <-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Yi0 entry(strlit "a") [a;b;c;d])by(unfold entry,Yi0,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:Yi0 entry(strlit "b") [e;f;g;h])by(unfold entry,Yi0,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YaQL entry _ _ _ _ _ _ _ _ A B)as(r0&r1&r2&r3&k&Out&Small&Sum);change(evaluate(Yh guestFn_u256_add_carry,entry)=(Some(panSem.Return ret),u))in Run;rewrite Run in Out;injection Out as ->.
set(st:=set_var(strlit "s") (packed[r0;r1;r2;r3;k]) (set_locals(locals s)u))in*.
assert(S:Yi0 st(strlit "s") [r0;r1;r2;r3;k])by(unfold st,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(evaluate(panLang.Return(YaM7(strlit "s")),st)=(Some(panSem.Return v),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite(YaM8 _ _ _ _ _ _ _ S)in Tail;injection Tail as<- _.
unfold number;do 4 eexists;split;[reflexivity|rewrite Sum;apply YaS2,Small].
Qed.
Theorem YaS4 {F} (s t:state 64 F)a b c d e f g h v:code s=Yi ->Yi0 s(strlit "x") [a;b;c;d] ->Yi0 s(strlit "m") [e;f;g;h] ->evaluate(Yh guestFn_mod_half,s)=(Some(panSem.Return v),t) ->number v(YaS1(limbs_value[a;b;c;d]) (limbs_value[e;f;g;h])).
Proof.
intros C X M E;change(Yh guestFn_mod_half)with(Seq(If(YaLo(strlit "x")) (panLang.Return(YaLn(strlit "x")))panLang.Skip)YaMA)in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite(YaOo _ _ _ _ _ _ X)in E.
unfold YaS1;destruct(N.even _)eqn:Even.
- change(negb(bool_decide(YSy true=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;rewrite(YaLq _ _ _ _ _ _ X)in E;injection E as<- _.
unfold number;do 4 eexists;split;[reflexivity|exact(YaLP[a;b;c;d])].
- change(negb(bool_decide(YSy false=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;exact(YaS3 s t _ _ _ _ _ _ _ _ v C X M E).
Qed.
End Qa2J.
Module Qa2K.
Import Base.
Import Qa24 Qa25 Qa2B Qa2F.
Open Scope N_scope.
Fixpoint split_digits(count:nat)n:=match count with O=>[] |S k=>YEy n::split_digits k(Y1K n)end.
Lemma YaS5 k n:List.length(split_digits k n)=k.
Proof. revert n;induction k;intros;cbn;auto. Qed.
Lemma split_value k n:n<base32^N.of_nat k ->Yv9(split_digits k n)=n.
Proof.
revert n;induction k as[|k IH];intros n Fits.
- change(n<1)in Fits;change(0=n);lia.
- rewrite Nat2N.inj_succ,N.pow_succ_r' in Fits.
change(YEy n+base32*Yv9(split_digits k(Y1K n))=n).
rewrite IH;[symmetry;apply YaQ2|apply N.div_lt_upper_bound;[discriminate|exact Fits]].
Qed.
Definition bn_mul a b:=YaRY(split_digits 8 a) (split_digits 8 b).
Definition equivalent a b:=a mod Yh0=b mod Yh0.
Lemma YaS6 a b:a<Yh0 ->b<Yh0 ->bn_mul a b<Yh0/\ equivalent(YCB*bn_mul a b) (a*b).
Proof.
intros A B;assert(P:Yh0<base32^8)by(vm_compute;reflexivity).
pose proof(YaRZ(split_digits 8 a) (split_digits 8 b) (YaS5 8 a) (YaS5 8 b))as H.
rewrite(split_value 8 a ltac:(change(a<base32^8);lia)),(split_value 8 b ltac:(change(b<base32^8);lia))in H;exact(H A B).
Qed.
Lemma YaS7 a b k:equivalent a b ->equivalent(a*k) (b*k).
Proof. unfold equivalent;intro H;rewrite(N.Div0.mul_mod a k Yh0),(N.Div0.mul_mod b k Yh0),H;reflexivity. Qed.
Definition YJi:N:=20988524275117001072002809824448087578619730785600314334253784976379291040311.
Definition Y3Q:N:=14921786541159648185948152738563080959093619838510245177710943249661917737183.
Local Opaque bn_mul.
Lemma YaS8 a b:a<Yh0 ->b<Yh0 ->equivalent(bn_mul a b) (a*b*YJi).
Proof.
intros A B;destruct(YaS6 a b A B)as[_ H].
pose proof(YaS7 _ _ YJi H)as Scaled.
rewrite<-N.mul_assoc,(N.mul_comm(bn_mul a b)YJi),N.mul_assoc in Scaled.
unfold equivalent in*;rewrite<-Scaled,N.Div0.mul_mod.
change((YCB*YJi)mod Yh0)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
  Theorem YaS9 top lead inv:top<Yh0 ->lead<Yh0 ->inv<Yh0 ->equivalent(inv*lead)1 ->bn_mul(bn_mul top(bn_mul inv Y3Q))lead=top.
Proof.
intros T L I Unit.
assert(S:Y3Q<Yh0)by(vm_compute;reflexivity).
pose proof(proj1(YaS6 _ _ I S))as IS.
pose proof(proj1(YaS6 _ _ T IS))as QS.
pose proof(proj1(YaS6 _ _ QS L))as Reduced.
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv Y3Q))lead)top).
{ eapply eq_trans;[exact(YaS8 _ _ QS L)|].
pose proof(YaS7 _ _(lead*YJi) (YaS8 _ _ T IS))as Q.
replace(bn_mul top(bn_mul inv Y3Q)*lead*YJi)with(bn_mul top(bn_mul inv Y3Q)*(lead*YJi))by ring.
eapply eq_trans;[exact Q|].
pose proof(YaS7 _ _(top*YJi*lead*YJi) (YaS8 _ _ I S))as C.
replace(top*bn_mul inv Y3Q*YJi*(lead*YJi))with(bn_mul inv Y3Q*(top*YJi*lead*YJi))by ring.
eapply eq_trans;[exact C|].
replace(inv*Y3Q*YJi*(top*YJi*lead*YJi))with((inv*lead)*(Y3Q*YJi^3*top))by(change(YJi^3)with(YJi*YJi*YJi);ring).
eapply eq_trans;[exact(YaS7 _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(YaS7(Y3Q*YJi^3)1 top ltac:(vm_compute;reflexivity))as Last.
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
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qa21 QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1z Qa26 Qa2I Qa21.
Definition Y4T x y m:=if x<?y then x+m-y else x-y.
Lemma YaSA x y m:x<y ->y<m ->x<m ->m<YVY -> (YaRx x y+m)mod YVY=x+m-y.
Proof.
intros XY YM XM M;unfold YaRx;rewrite(proj2(N.ltb_lt _ _)XY).
replace(YVY+x-y+m)with((x+m-y)+1*YVY)by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.
Definition YaSB:=panLang.Call(Some(Some(Local,strlit "d"),None))(strlit "u256_add") [Var Local(strlit "d");Var Local(strlit "m")]:prog 64.
Lemma YaSC {F} (s t:state 64 F)d m v:code s=Yi ->YpC s(strlit "d")d ->YpC s(strlit "m")m ->evaluate(Seq YaSB(panLang.Return(Var Local(strlit "d"))),s)=(Some(panSem.Return v),t) ->number v((d+m)mod YVY).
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
Theorem YaSD {F} (s t:state 64 F)x y m v:code s=Yi ->YpC s(strlit "x")x ->YpC s(strlit "y")y ->YpC s(strlit "m")m ->x<m ->y<m ->m<YVY ->evaluate(Yh guestFn_mod_sub,s)=(Some(panSem.Return v),t) ->number v(Y4T x y m).
Proof.
intros C X Y M Xb Yb Mb E;cbn[Yh guestFn_mod_sub body]in E.
destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&cmp&u&last&Args&L&Run&Tail&End).
pose proof(@YaP7 F s _ _ x y args p ls sh cmp u C X Y Args L Run)as ->.
set(mid:=set_var(strlit "lt") (ValWord(YSy(x<?y))) (set_locals(locals s)u))in*.
assert(Xm:YpC mid(strlit "x")x/\ YpC mid(strlit "y")y/\ YpC mid(strlit "m")m).
{ unfold mid,YpC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Xm as(Xm&Ym&Mm).
destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))Tail)as(vs&sub&l&shape&d&z&fin&V&Look&R&Rest&End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(@YaRy F mid _ _ x y vs sub l shape d z Cm Xm Ym V Look R)as Diff.
set(st:=set_var(strlit "d")d(set_locals(locals mid)z))in*.
assert(Cst:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)Cm).
assert(Dst:YpC st(strlit "d") (YaRx x y)).
{ exists d;split;[unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Diff]. }
assert(Mst:YpC st(strlit "m")m)by(unfold st,YpC;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mm).
set(guard:=Cmp Equal(Var Local(strlit "lt")) (panLang.Const(n2w 1)):exp 64).
assert(G:eval st guard=Some(ValWord(if x<?y then n2w 1 else n2w 0))).
{ unfold guard,st,mid;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(x<?y);reflexivity. }
change(evaluate(Seq(If guard YaSB panLang.Skip) (panLang.Return(Var Local(strlit "d"))),st)=(Some(panSem.Return v),fin))in Rest.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest;rewrite G in Rest.
unfold Y4T;destruct(N.ltb_spec x y)as[Lt|Ge].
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
Definition represents a u x:=x<Yh0/\ equivalent(a*x)u.
Lemma YaSE a b k:equivalent a b ->equivalent(a+k) (b+k).
Proof. unfold equivalent;intro H;rewrite(N.Div0.add_mod a k),(N.Div0.add_mod b k),H;reflexivity. Qed.
Lemma YaSF a b k:equivalent(a+k) (b+k) ->equivalent a b.
Proof.
intro H;pose proof(YaSE _ _(Yh0-k mod Yh0)H)as E;unfold equivalent in*.
rewrite<-!N.add_assoc in E.
assert(K:(k+(Yh0-k mod Yh0))mod Yh0=0).
{ rewrite<-(N.Div0.add_mod_idemp_l k(Yh0-k mod Yh0)Yh0),(N.add_comm(k mod Yh0)),N.sub_add by(apply N.lt_le_incl,N.mod_lt;vm_compute;discriminate);apply N.Div0.mod_same. }
rewrite(N.Div0.add_mod a),(N.Div0.add_mod b),K,!N.add_0_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma YaSG x y:equivalent(x*2) (y*2) ->equivalent x y.
Proof.
intro H;pose proof(YaS7 _ _((Yh0+1)/2)H)as E.
rewrite<-!N.mul_assoc in E;change(2*((Yh0+1)/2))with(1+1*Yh0)in E.
unfold equivalent in*;rewrite(N.Div0.mul_mod x),(N.Div0.mul_mod y),N.Div0.mod_add in E;change(1 mod Yh0)with 1 in E;rewrite !N.mul_1_r,!N.Div0.mod_mod in E;exact E.
Qed.
Lemma YaSH x:let z:=YaS1 x Yh0 in z*2=if N.even x then x else x+Yh0.
Proof.
unfold YaS1;destruct(N.even x)eqn:Ex.
- apply N.even_spec in Ex as[j ->];rewrite N.div2_double;lia.
- assert(Even:N.even(x+Yh0)=true)by(rewrite N.even_add,Ex;reflexivity).
apply N.even_spec in Even as[j Eq];rewrite Eq,N.div2_double;lia.
Qed.
Lemma YaSI a u x:N.even u=true ->represents a u x ->represents a(N.div2 u) (YaS1 x Yh0).
Proof.
intros Even[Bound Rep];pose proof(YaSH x)as Balance.
assert(Pos:0<Yh0)by(vm_compute;reflexivity).
change(YaS1 x Yh0*2=if N.even x then x else x+Yh0)in Balance;split;[destruct(N.even x);lia|].
apply YaSG;rewrite<-N.mul_assoc,Balance;apply N.even_spec in Even as[k Eq].
assert(U:N.div2 u*2=u)by(rewrite Eq,N.div2_double;lia);rewrite U.
destruct(N.even x);[exact Rep|];rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rep.
Qed.
Lemma YaSJ a u v x y:v<=u ->represents a u x ->represents a v y ->represents a(u-v) (Y4T x y Yh0).
Proof.
intros Le[X Rx] [Y Ry];split.
- unfold Y4T;destruct(N.ltb_spec x y);lia.
- apply(YaSF _ _ v).
replace(u-v+v)with u by lia.
assert(E:equivalent(a*Y4T x y Yh0+v) (a*Y4T x y Yh0+a*y)).
{ rewrite(N.add_comm _ v),(N.add_comm _(a*y));apply YaSE;symmetry;exact Ry. }
eapply eq_trans;[exact E|];rewrite<-N.mul_add_distr_l.
unfold Y4T;destruct(N.ltb_spec x y).
+replace(x+Yh0-y+y)with(x+Yh0)by lia;rewrite N.mul_add_distr_l;unfold equivalent;rewrite N.Div0.mod_add;exact Rx.
+replace(x-y+y)with x by lia;exact Rx.
Qed.
Lemma YaSK a:represents a a 1/\ represents a Yh0 0.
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
Import Qa24.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qa21 Qa1b Qft Qa1f QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qft Qa1g Qa1z Qa1e Qa21 Qa2J Qa2M Qa23 QgB.
Definition YaSL {F} (s:state 64 F)a key aux:=exists u x,YpC s key u/\ YpC s aux x/\ represents a u x.
Lemma YaSM {F} (s t:state 64 F)a key aux:FLOOKUP(locals t)key=FLOOKUP(locals s)key ->FLOOKUP(locals t)aux=FLOOKUP(locals s)aux ->YaSL s a key aux ->YaSL t a key aux.
Proof. intros K A(u&x&U&X&P);exists u,x;split;[apply(YaPG s);assumption|split;[apply(YaPG s);assumption|exact P]]. Qed.
Lemma YaSN {F} (s t:state 64 F)aux x m:code s=Yi ->YpC s aux x ->YpC s(strlit "m")m ->evaluate(YaMG aux,s)=(None,t) ->YpC t aux(YaS1 x m).
Proof.
intros C(v&V&a&b&c&d& -> & <-) (w&W&e&f&g&h& -> & <-)E.
destruct(YaMW _ _ _ _ _ E)as(args&p&ls&sh&ret&u&A&L&Run&Slots).
cbn[extra.OPT_MMAP eval]in A;rewrite V,W in A;injection A as<-.
rewrite C,(YaM6(strlit "mod_half") (strlit "x") (strlit "m") (Yh guestFn_mod_half)Yht a b c d e f g h ltac:(discriminate)YaMH)in L;injection L as<- <- <-.
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(YaS4 entry u _ _ _ _ _ _ _ _ ret C);[| |exact Run].
all:unfold entry,Yi0,pair_args;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YaSO {F} (s t:state 64 F)key aux a b c d x m:key<>aux ->key<>strlit "m" ->code s=Yi ->Yi0 s key[a;b;c;d] ->YpC s aux x ->YpC s(strlit "m")m ->evaluate(YaLp key aux,s)=(None,t) ->YpC t aux(YaS1 x m).
Proof.
intros D K C H X M E;unfold YaLp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(YaLq _ _ _ _ _ _ H)in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
set(mid:=set_var key(packed(half_limbs[a;b;c;d]))s).
apply(YaSN mid t aux x m C);[| |exact E].
all:apply(YaPG s);try assumption;unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YaSP {F} (s t:state 64 F)a key aux:key<>aux ->key<>strlit "m" ->aux<>strlit "m" ->code s=Yi ->YpC s(strlit "m")Yh0 ->YaSL s a key aux ->evaluate(YaLw key aux,s)=(None,t) ->YaSL t a key aux/\ YpC t(strlit "m")Yh0/\ other_locals key aux s t.
Proof.
intros D K J;remember(clock s)as k eqn:Clock;revert s t Clock.
induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t Clock C M Side E.
destruct Side as(n&x&U&X&Rep);pose proof U as(v&V&i&j&l&o& -> &Eq).
assert(H:Yi0 s key[i;j;l;o])by exact V.
unfold YaLw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaOo _ _ _ _ _ _ H),Eq in E.
destruct(N.even n)eqn:Even;cbn[YSy ValWord bool_decide negb]in E.
2:{ injection E as<-;split;[exists n,x;auto|split;[exact M|red;reflexivity]]. }
destruct(clock s=?0)eqn:Valid;[discriminate E|apply N.eqb_neq in Valid];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaLp key aux,dec_clock s))as[r u]eqn:Step.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YaOp(dec_clock s)u key aux r i j l o D K J C H(YaPQ s _ _ X) (YaPQ s _ _ M)Step nt)as[-> [Hu[Qu Keep]]].
assert(Mu:YpC u(strlit "m")Yh0)by(apply(YaPG s);[apply Keep;congruence|exact M]).
pose proof(YaSO(dec_clock s)u key aux i j l o x Yh0 D K C H X M Step)as Xu.
assert(Uu:YpC u key(N.div2 n)).
{ eexists;split;[exact Hu|];unfold number;do 4 eexists;split;[reflexivity|rewrite<-Eq;exact(YaLP[i;j;l;o])]. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Mu ltac:(exists(N.div2 n),(YaS1 x Yh0);split;[exact Uu|split;[exact Xu|apply YaSI;assumption]])E)as(Post&Mod&Tail).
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
Import Qa24.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qa21 Qft QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qft Qa1z Qa26 Qa21 Qa2M Qa23 Qa2L Qa2N Qa20.
Lemma YaSQ {F} (s t:state 64 F)aux other x y m:code s=Yi ->YpC s aux x ->YpC s other y ->YpC s(strlit "m")m ->x<m ->y<m ->m<YVY ->evaluate(panLang.Call(Some(Some(Local,aux),None))(strlit "mod_sub") [Var Local aux;Var Local other;Var Local(strlit "m")],s)=(None,t) ->YpC t aux(Y4T x y m).
Proof.
intros C(a&A&X) (b&B&Y) (c&M&Mod)Xb Yb Mb E.
destruct(YaMW _ _ _ _ _ E)as(args&p&ls&sh&ret&u&Vs&L&Run&Slots).
cbn[extra.OPT_MMAP eval]in Vs;rewrite A,B,M in Vs;injection Vs as<-.
assert(D:FLOOKUP Yi(strlit "mod_sub")=Some([(strlit "x",Yht);(strlit "y",Yht);(strlit "m",Yht)],(Yh guestFn_mod_sub,Yht)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
exists ret;split;[rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence|].
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(YaSD entry u x y m ret C);try assumption.
all:unfold YpC,entry;cbn[locals set_locals];repeat rewrite FLOOKUP_UPDATE;first[exists a;split;[reflexivity|exact X]|exists b;split;[reflexivity|exact Y]|exists c;split;[reflexivity|exact Mod]].
Qed.
Definition YaSR {F} (s:state 64 F)a:=YaSL s a u_key x1_key/\ YaSL s a v_key x2_key/\ YpC s(strlit "m")Yh0.
Lemma YaSS {F} (s t:state 64 F)a: (forall k,k<>strlit "ult" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YaSR s a ->YaSR t a.
Proof.
intros Keep(U&V&M);split;[eapply(YaSM s);[apply Keep;discriminate|apply Keep;discriminate|exact U]|].
split;[eapply(YaSM s);[apply Keep;discriminate|apply Keep;discriminate|exact V]|apply(YaPG s);[apply Keep;discriminate|exact M]].
Qed.
Lemma YaST {F} (s t:state 64 F)a key other aux aux2 u v x y:key<>aux ->key<>aux2 ->key<>strlit "m" ->code s=Yi ->YpC s key u ->YpC s other v ->YpC s aux x ->YpC s aux2 y ->YpC s(strlit "m")Yh0 ->represents a u x ->represents a v y ->v<=u ->evaluate(YaP9 key other aux aux2,s)=(None,t) ->YaSL t a key aux/\ other_locals key aux s t.
Proof.
intros D D2 DM C U V X Y M Rx Ry Le E.
destruct(YaPA s t key other aux aux2 u v D C U V Le E)as(New&Q&Keep).
unfold YaP9 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[r|]st]eqn:B;[discriminate E|].
destruct(YaMW _ _ _ _ _ B)as(args&p&ls&sh&ret&z&A&L&Run&Slots).
assert(Move:forall k n,k<>key ->YpC s k n ->YpC st k n)by(intros k n Diff;apply YaPG;rewrite Slots,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cs:code st=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
pose proof(YaSQ st t aux aux2 x y Yh0 Cs(Move aux x ltac:(congruence)X) (Move aux2 y ltac:(congruence)Y) (Move(strlit "m")Yh0 ltac:(congruence)M) (proj1 Rx) (proj1 Ry)ltac:(vm_compute;reflexivity)E)as Updated.
split;[exists(u-v),(Y4T x y Yh0);split;[exact New|split;[exact Updated|apply YaSJ;assumption]]|exact Keep].
Qed.
Theorem YaSU {F} (s t:state 64 F)a:code s=Yi ->YaSR s a ->evaluate(YaOv,s)=(None,t) ->YaSR t a.
Proof.
intros C I E;rewrite YaPK in E.
destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&z&last&Args&L&Run&Branch&End).
destruct I as[(u&x&U&X&Rx) [(v&y&V&Y&Ry)M]].
pose proof(@YaP7 F s u_key v_key u v args p ls sh ret z C U V Args L Run)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YSy(u<?v))) (set_locals(locals s)z))in*.
assert(Move:forall key n,key<>strlit "ult" ->YpC s key n ->YpC entry key n)by(intros key n D;apply YaPG;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
apply(YaSS last);[intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence|].
unfold YaPJ in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YSy(u<?v))))by(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(u<?v)eqn:Ord;cbn[YSy ValWord word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(YaST entry last a v_key u_key x2_key x1_key v u y x ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ce(Move v_key v ltac:(discriminate)V) (Move u_key u ltac:(discriminate)U) (Move x2_key y ltac:(discriminate)Y) (Move x1_key x ltac:(discriminate)X) (Move(strlit "m")Yh0 ltac:(discriminate)M)Ry Rx ltac:(lia)Branch)as[New Keep].
split;[exists u,x;split;[|split;[|exact Rx]]; (eapply(YaPG entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
split;[exact New|eapply(YaPG entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]]].
- apply N.ltb_ge in Ord.
destruct(YaST entry last a u_key v_key x1_key x2_key u v x y ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Ce(Move u_key u ltac:(discriminate)U) (Move v_key v ltac:(discriminate)V) (Move x1_key x ltac:(discriminate)X) (Move x2_key y ltac:(discriminate)Y) (Move(strlit "m")Yh0 ltac:(discriminate)M)Rx Ry Ord Branch)as[New Keep].
split;[exact New|];split;[exists v,y;split;[|split;[|exact Ry]]; (eapply(YaPG entry);[apply Keep;discriminate|apply Move;[discriminate|assumption]])|].
eapply(YaPG entry);[apply Keep;discriminate|apply Move;[discriminate|exact M]].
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
Import QT QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qa6 Qet.
Local Opaque evaluate.
Definition YaSV:=match Yh guestFn_calculate_message_call_gas with|DecCall _ _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition YaSW:=panLang.Return(panLang.RStruct[Op Add[Var Local(strlit "g");Var Local(strlit "extra_gas")];Op Add[Var Local(strlit "g");Var Local(strlit "stipend")]]):prog 64.
Lemma YaSX {F} (s t:state 64 F)g extra stipend out:Ya s(strlit "g")g ->Ya s(strlit "extra_gas")extra ->Ya s(strlit "stipend")stipend ->evaluate(YaSW,s)=(Some(panSem.Return out),t) ->out=panSem.RStruct[ValWord(g+extra)%w;ValWord(g+stipend)%w].
Proof.
intros G E S Run;apply YuE in Run;cbn[eval extra.OPT_MMAP]in Run;rewrite !G,E,S in Run.
change(Some(panSem.RStruct[ValWord(g+(extra+n2w 0))%w;ValWord(g+(stipend+n2w 0))%w])=Some out)in Run.
rewrite !(proj1 WORD_ADD_0)in Run;congruence.
Qed.
Ltac msg_locals:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;cbn;assumption||reflexivity.
Lemma YaSY {F} (s t:state 64 F)g mx stipend out:Ya s(strlit "g")g ->Ya s(strlit "mx")mx ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "stipend")stipend ->evaluate(Seq(If(Cmp Lower(Var Local(strlit "mx")) (Var Local(strlit "g"))) (Assign Local(strlit "g") (Var Local(strlit "mx")))panLang.Skip)YaSW,s)=(Some(panSem.Return out),t) ->let f:=if w2n mx<? w2n g then mx else g in out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w].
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
Theorem YaSZ {F} (s t:state 64 F)left request stipend out:Ya s(strlit "gas_left")left ->Ya s(strlit "gas")request ->Ya s(strlit "stipend")stipend ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "memory_cost") (n2w 0) ->evaluate(YaSV,s)=(Some(panSem.Return out),t) ->exists f,out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w] /\ w2n f=N.min(w2n request) (w2n left-w2n left/64).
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
Module QEe.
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
Import QT QN QU QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qax Qa6 Qet.
Local Opaque evaluate.
Import Qa2P.
Lemma YaSa {F} (s t:state 64 F)out:Ya s(strlit "a") (n2w 0) ->Ya s(strlit "b") (n2w 0) ->evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 0).
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum&u&V&Run&_).
cbn[eval extra.OPT_MMAP]in V;rewrite A,B in V;change(Some(ValWord(n2w 0))=Some sum)in V;injection V as<-.
set(entry:=set_var(strlit "s") (ValWord(n2w 0))s)in*.
assert(S:Ya entry(strlit "s") (n2w 0))by(unfold entry;msg_locals).
assert(X:Ya entry(strlit "a") (n2w 0))by(unfold entry;msg_locals).
assert(G:eval entry(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite S,X;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
change(evaluate(panLang.Return(Var Local(strlit "s")),entry)=(Some(panSem.Return out),u))in Tail.
apply YuE in Tail;change(FLOOKUP(locals entry) (strlit "s")=Some out)in Tail;rewrite S in Tail;congruence.
Qed.
Definition YaSb:=match Yh guestFn_calculate_message_call_gas with|DecCall _ _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition forwarded(request left stipend:word 64)out:=exists f:word 64,out=panSem.RStruct[ValWord f;ValWord(f+stipend)%w] /\ w2n f=N.min(w2n request) (w2n left-w2n left/64).
Lemma YaSc {F} (s t:state 64 F)left request stipend out:code s=Yi ->Ya s(strlit "gas_left")left ->Ya s(strlit "gas")request ->Ya s(strlit "stipend")stipend ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "memory_cost") (n2w 0) ->evaluate(YaSb,s)=(Some(panSem.Return out),t) ->forwarded request left stipend out.
Proof.
intros C L R S X M E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&mid&z&Args&D&Call&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,M in Args;injection Args as<-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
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
Definition YKy:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)] :v 64.
Lemma YaSd {F} (s t:state 64 F)out:FLOOKUP(locals s) (strlit "a")=Some YKy ->evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 1).
Proof.
intros V E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv[Yh guestFn_u256_is_zero body]in p in lazymatch form with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval extra.OPT_MMAP];rewrite !V;reflexivity)end end.
pose proof(guard_return _ _ _ _ _ _ _ G E)as B;change(Some(ValWord(n2w 1))=Some out)in B;congruence.
Qed.
Lemma YaSe {F} (s mid:state 64 F)args pc ls rt val:code s=Yi ->FLOOKUP(locals s) (strlit "value")=Some YKy ->extra.OPT_MMAP(eval s) [Var Local(strlit "value")]=Some args ->lookup_code(code s) (strlit "u256_is_zero")args=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->val=ValWord(n2w 1).
Proof.
intros C V A D E;cbn[extra.OPT_MMAP eval]in A;rewrite V in A;injection A as<-.
assert(Found:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of E with evaluate(_,?entry)=_=>exact(YaSd entry mid val ltac:(vm_compute;reflexivity)E)end.
Qed.
Theorem YaSf {F} (s t:state 64 F)left request out:code s=Yi ->Ya s(strlit "gas_left")left ->Ya s(strlit "gas")request ->Ya s(strlit "extra_gas") (n2w 0) ->Ya s(strlit "memory_cost") (n2w 0) ->evaluate(Yh guestFn_calculate_message_call_gas,s)=(Some(panSem.Return out),t) ->exists stipend, (stipend=n2w 0 \/stipend=n2w 2300) /\ (FLOOKUP(locals s) (strlit "value")=Some YKy ->stipend=n2w 0) /\ forwarded request left stipend out.
Proof.
intros C L R X M E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&mid&z&Args&Found&Call&Tail&_).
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
End QEe.
Module Qq6.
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
Import QT QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa6 Qet.
Local Opaque evaluate.
Import QEe Qa2P.
Lemma YaSg(a b:word 64) :word_or a b=n2w 0 ->a=n2w 0/\ b=n2w 0.
Proof.
intro E;apply(f_equal w2n)in E;unfold word_or in E;rewrite w2n_n2w in E;change(w2n(n2w 0:word 64))with 0 in E.
assert(log_bound:forall w:word 64,N.log2(w2n w)<64).
{ intro w;pose proof(w2n_lt w)as B;change(w2n w<2^64)in B;destruct(N.eq_dec(w2n w)0)as[->|nz];[reflexivity|apply(proj1(N.log2_lt_pow2(w2n w)64 ltac:(lia)));exact B]. }
rewrite N.mod_small in E by(change(N.lor(w2n a) (w2n b)<2^64);destruct(N.eq_dec(N.lor(w2n a) (w2n b))0)as[->|nz];[reflexivity|apply(proj2(N.log2_lt_pow2(N.lor(w2n a) (w2n b))64 ltac:(lia)));rewrite N.log2_lor;pose proof(log_bound a);pose proof(log_bound b);lia]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite<- (n2w_w2n a),A|rewrite<- (n2w_w2n b),B];reflexivity.
Qed.
Definition Yjv(a b c d:word 64) :=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d].
Lemma YaSh {F} (s t:state 64 F)a b c d out:FLOOKUP(locals s) (strlit "a")=Some(Yjv a b c d) ->Yjv a b c d<>YKy ->evaluate(Yh guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) ->out=ValWord(n2w 0).
Proof.
intros V nz E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv[Yh guestFn_u256_is_zero body]in p in lazymatch form with Seq(If ?g _ _)_=>assert(G:eval s g=Some(ValWord(n2w 0)))end end.
{ cbn[eval extra.OPT_MMAP];rewrite !V.
change(Some(ValWord(if bool_decide(word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
destruct(bool_decide _)eqn:Z;[|reflexivity];apply bool_decide_spec in Z.
apply YaSg in Z as[->Z];apply YaSg in Z as[->Z];apply YaSg in Z as[->Z];apply YaSg in Z as[->_];contradiction nz;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G E)as Tail;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return out),t))in Tail.
apply YuE in Tail;injection Tail as<-;reflexivity.
Qed.
End Qq6.
