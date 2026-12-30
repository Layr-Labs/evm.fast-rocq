From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0007 ProofBatch0004 ProofBatch0009 ProofBatch0008 ProofBatch0005 ProofBatch0006 ProofBatch0010 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require backend_common wordLang.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qalo.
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
Import Qag QmJ QaMD QJw Qdr.
Import QboA Q75.
Import QPo QAi Qrp.
Import QqD.
Import QdG Qdt QaYr QgZ Qbp Qdx.
Definition pre_guard i : exp 64 :=Cmp Equal(Var Local(strlit "idx")) (panLang.Const i).
Definition Ycv6 i name tail :=Seq(If(pre_guard i) (YkV name)panLang.Skip)tail.
Inductive pre_plan : prog 64 -> Type :=
| Last p : pre_plan p
| Arm i name tail : pre_plan tail -> pre_plan(Ycv6 i name tail).
Definition YNp:=Yh guestFn_run_precompile.
Definition Ya7k : pre_plan YNp.
Proof.
unfold YNp;cbn[Yh guestFn_run_precompile body];
repeat first[refine(Arm _ _ _ _)|exact(Last _)].
Defined.
Definition Yk4Z(d:option bool) (left right:option N) :=match d with
| Some true=>left|Some false=>right|None=>YCC N.max left right end.
Fixpoint pre_price decide c p(plan:pre_plan p) :=match plan with
| Last q=>YdL c q
| Arm i name tail rest=>Ylp 5(Yk4Z(decide i) (YdL c(YkV name))
(Ylp 1(pre_price decide c tail rest)))
end.









Definition YgY6 := [strlit "blake2_g";strlit "blake2b_f";strlit "st_le64";strlit "pre_blake2f";strlit "pre_identity"].
Definition YgZa := List.fold_left YtH YgY6 Yeuq.
Theorem YkVy {F} : @Ydk F(YaZ YgZa).
Proof. exact(QbP.YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)YgY6 Yeuq YiPx). Qed.
End Qalo.

Module Qb1n.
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
Import Qhw Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Definition Yik7 := List.fold_left YtH[strlit "fn_inv";strlit "fp_inv";strlit "ec_to_affine"] (YeYI YgZa).
Definition Yik3 := Ybnc Yik7(strlit "ec_mul2").
Definition YkAJ := [strlit "secp256k1_recover";strlit "secp256k1_ecrecover";strlit "pre_ecrecover"].
Definition Ybxj := List.fold_left YtH YkAJ Yik3.
Lemma YdQC {F} : @Ydk F(YaZ Ybxj).
Proof.
apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)).
apply YdgL,(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)).
apply YgQv,YkVy.
Qed.
End Qb1n.

Module Qbqz.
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
Import QbN QaC Qg1 Qa7 QaMD.
Import QRB Qd3 Qiz QcBo QPo QqD Qib.
Import QaYr Qb1n QZn Qdz QaP QOO Qml.
Definition YasB d:=match first_loop(Yh d)with Some(g,b)=>(g,b)|None=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YdND d:=match first_loop(snd(YasB d))with Some(g,b)=>(g,b)|None=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YcUp callee d := normal_quote_using(YbQ8 callee)callee(snd(YasB d)).
Definition Yc2G callee d :=normal_quote_using(fun g b=>option_map(fun n=>(YI(While g b)+n)*23) (YcUp callee d))callee(Yh d).
Lemma YlLO {F} key g b : framed key(While g b)=true ->
@acts F key(While g b) (fun w=>w).
Proof.
intros K s w H;destruct(evaluate(While g b,s))as[[r|]t]eqn:E;
[destruct r;try exact Logic.I;exfalso;exact(YaSI _ _ _ _ E)|
unfold Yuo,Ya;rewrite(Ybl _ _ K _ _ _ E Logic.I);exact H].
Qed.
Lemma YiQX {F} key p q f : @acts F key p(fun w=>w) -> @acts F key q f -> @acts F key(Seq p q)f.
Proof. intros A B;exact(YceS _ _ _ _ _ A B). Qed.
Lemma YjLJ {F} key p : nested_stride key p=Some 0 -> @acts F key p(fun w=>w).
Proof. intros K s w H;pose proof(@YhS F key p 0 K s w H)as R;cbn beta in R;rewrite(proj1 WORD_ADD_0)in R;exact R. Qed.
Ltac YeSv := first[apply YlLO;reflexivity|apply Ybnb;reflexivity|
apply YjLJ;reflexivity].
Ltac counter_tail := first[apply YhS;reflexivity|apply YcGT;[discriminate|counter_tail]|
apply Yeeh;[discriminate|counter_tail]|apply YiQX;[YeSv|counter_tail]].
Lemma YjKA {F} : @acts F(strlit "k") (snd(YasB guestFn_fq12_mul)) (fun w=>(w+n2w 1)%w).
Proof. cbn[YasB first_loop Yh guestFn_fq12_mul body snd];counter_tail. Qed.
Lemma YlhD {F} : @acts F(strlit "k") (snd(YasB guestFn_fq12_sqr)) (fun w=>(w+n2w 1)%w).
Proof. cbn[YasB first_loop Yh guestFn_fq12_sqr body snd];counter_tail. Qed.

Lemma YgjD {F} key b(w:word 64)price :
@acts F key b(fun v=>(v+n2w 1)%w) -> @Ycm F YI b price ->
let guard:=Cmp Lower(Var Local key) (panLang.Const w)in let p:=While guard b in
@Ycm F YI p(YI p+(YI p+price)*w2n w).
Proof.
intros stride paid guard p s r t k M E nt W.
set(rank:=fun st:state 64 F=>w2n w-Yuf w2n st key).
apply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(YnI YI guard b(fun st n=>mapped st /\ n=rank st)price);
[|exact(conj M eq_refl)|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz _ Run ok;split;[intros h;exact(paid(dec_clock st)res u h Map Run ok)|].
destruct(lower_true _ _ _ _ G nz)as(x & y & X & Y & LT);injection Y as <-.
pose proof(stride(dec_clock st)x X)as Delta;rewrite Run in Delta.
unfold rank;rewrite(YvB _ _ _ _ X).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
assert(Next:w2n(x+n2w 1)%w=w2n x+1).
{ unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;pose proof(w2n_lt w);lia. }
exists(w2n w-(w2n x+1));split;[lia|];split;[exact(YP _ _ _ _ Run Map)|].
rewrite(YvB _ _ _ _ Delta),Next;reflexivity.
Qed.
Definition YeiG :=indexed_address(strlit "a") (strlit "i")32.
Lemma YfFd {F} key p(s t:state 64 F) : mapped s ->
evaluate(Dec key(Comb[One;One;One;One]) (panLang.Load(Comb[One;One;One;One])YeiG)p,s)=(None,t) ->
exists w,eval s YeiG=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdH _ _ _ _ _ _ E)as(v & u & Read & _).
cbn[eval]in Read;destruct(eval s YeiG)as[[[w]| | ]|]eqn:A;try discriminate Read.
exists w;split;[reflexivity|]. unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec(pred_set.IN w(memaddrs s)))as[Loc|]in Read;[|destruct(is_wf_shape _ _)in Read;discriminate Read].
rewrite(proj2 M)in Loc;destruct(YBS _ Loc);lia.
Qed.

Lemma YjKx {F} c n : @Ydk F c -> YcUp c guestFn_fq12_mul=Some n ->
@Ycm F YI(snd(YasB guestFn_fq12_mul))n.
Proof.
intro env;apply YAk;[exact env|].
cbn[YasB first_loop Yh guestFn_fq12_mul body snd loop_obligations];repeat split.
intros j Q;set(g:=fst(YdND guestFn_fq12_mul));set(b:=snd(YdND guestFn_fq12_mul)).
change(YbQ8 c g b=Some j)in Q;unfold YbQ8 in Q.
destruct(YdL c b)as[h|]eqn:H;[|discriminate Q];injection Q as <-.
apply(Yes7 g b(strlit "a") (strlit "i")32 h);try reflexivity;
[intros s t M E;eapply YfFd;[exact M|exact E]|lia|exact(@Ye7 F _ env _ _ H)].
Qed.
Lemma YjKC {F} c n : @Ydk F c -> Yc2G c guestFn_fq12_mul=Some n ->
@Ycm F YI(Yh guestFn_fq12_mul)n.
Proof.
intro env;apply YAk;[exact env|].
cbn[Yh guestFn_fq12_mul body loop_obligations];repeat split.
intros j Q;destruct(YcUp c guestFn_fq12_mul)as[h|]eqn:H;[|discriminate Q];injection Q as <-.
exact(@YgjD F(strlit "k") (snd(YasB guestFn_fq12_mul)) (n2w 23)h
YjKA(YjKx c h env H)).
Qed.

Lemma YlhC {F} c n : @Ydk F c -> YcUp c guestFn_fq12_sqr=Some n ->
@Ycm F YI(snd(YasB guestFn_fq12_sqr))n.
Proof.
intro env;apply YAk;[exact env|].
cbn[YasB first_loop Yh guestFn_fq12_sqr body snd loop_obligations];repeat split.
intros j Q;set(g:=fst(YdND guestFn_fq12_sqr));set(b:=snd(YdND guestFn_fq12_sqr)).
change(YbQ8 c g b=Some j)in Q;unfold YbQ8 in Q.
destruct(YdL c b)as[h|]eqn:H;[|discriminate Q];injection Q as <-.
apply(Yes7 g b(strlit "a") (strlit "i")32 h);try reflexivity;
[intros s t M E;eapply YfFd;[exact M|exact E]|lia|exact(@Ye7 F _ env _ _ H)].
Qed.
Lemma YlhE {F} c n : @Ydk F c -> Yc2G c guestFn_fq12_sqr=Some n ->
@Ycm F YI(Yh guestFn_fq12_sqr)n.
Proof.
intro env;apply YAk;[exact env|].
cbn[Yh guestFn_fq12_sqr body loop_obligations];repeat split.
intros j Q;destruct(YcUp c guestFn_fq12_sqr)as[h|]eqn:H;[|discriminate Q];injection Q as <-.
exact(@YgjD F(strlit "k") (snd(YasB guestFn_fq12_sqr)) (n2w 23)h
YlhD(YlhC c h env H)).
Qed.
Definition Yeup:=187492706844575399752147.
Definition Yeus:=187492706844620113211750.
Example checked_field_products :
(Yc2G(YaZ Ybxj)guestFn_fq12_mul,Yc2G(YaZ Ybxj)guestFn_fq12_sqr)=
(Some Yeup,Some Yeus).
Proof. vm_compute;reflexivity. Qed.
Definition YgHa:=Ybxj |+ (strlit "fq12_mul",Yeup) |+ (strlit "fq12_sqr",Yeus).
Local Opaque YdL Yc2G Ybxj.
Lemma Ykh6 {F} : @Ydk F(YaZ YgHa).
Proof.
assert(M:FLOOKUP Yi(strlit "fq12_mul")=Some([(strlit "d",One);(strlit "a",One);(strlit "b",One)],(Yh guestFn_fq12_mul,One)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yi(strlit "fq12_sqr")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_sqr,One)))by(vm_compute;reflexivity).
pose proof(@YmI F _ _ _ _ _ _ YdQC M(@YjKC F(YaZ Ybxj)Yeup YdQC(f_equal fst checked_field_products)))as first.
exact(@YmI F _ _ _ _ _ _ first S(@YlhE F(YaZ Ybxj)Yeus YdQC(f_equal snd checked_field_products))).
Qed.
End Qbqz.

Module Qcfq.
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
Import Qhw Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Import Qbqz.
Definition YhM4 :=[strlit "fe_mul";strlit "fe_sqr";strlit "fe_mul_small";strlit "ecp_double";strlit "ecp_add";strlit "ecp_mul";
strlit "fq_inv";strlit "bn254_g1_to_bytes";strlit "bn254_g1_add";strlit "bn254_g1_mul";strlit "pre_alt_bn128_add";strlit "pre_alt_bn128_mul"].
Definition YcgL:=List.fold_left YtH YhM4 YgHa.
Lemma YcJq {F} : @Ydk F(YaZ YcgL).
Proof. apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)),Ykh6. Qed.
End Qcfq.

Module QcSE.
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
Import Qhw Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Import Qcfq.
Definition YjHU := List.map strlit["bn254_init";"fe_set_one";"fq_to_mont";"fq_add";"bn254_parse_g1";"is_zero_bytes";"fq_sub";"fq2_mul";"fe_add";"memeq";"bn254_parse_g2";"fe_is_zero";"fe_eq";"fe_sub";"ecp_is_inf";"fq12_twist";"fq12_cast";"fq_neg";"fe_neg";"ecp_linefunc";"fq12_frob"].
Definition YcsK:=List.fold_left YtH YjHU YcgL.
Definition YcYf:=List.fold_left Ybnc(List.map strlit["bn254_miller_raw";"fq12_pow_words"])YcsK.
Lemma YjHY {F} : @Ydk F(YaZ YcYf).
Proof.
apply(YoB Ybnc(fun t=>@Ydk F(YaZ t)) (@YdgL F)).
apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)),YcJq.
Qed.
End QcSE.

Module QbMA.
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
Import QazA.
Local Opaque evaluate.
Theorem YhMx {F} (s:state 64 F)a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 :
YhX s(strlit "a") [a0;a1;a2;a3;a4;a5] -> YhX s(strlit "b") [b0;b1;b2;b3;b4;b5] ->
exists r0 r1 r2 r3 r4 r5 k,fst(evaluate(Yh guestFn_bls_fp_add_raw,s))=
Some(panSem.Return(packed[r0;r1;r2;r3;r4;r5;k])).
Proof.
unfold YhX;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
destruct(word_add_carry a4 b4 k3)as[r4 k4]eqn:L4.
destruct(word_add_carry a5 b5 k4)as[r5 k5]eqn:L5.
exists r0,r1,r2,r3,r4,r5,k5;cbn[Yh guestFn_bls_fp_add_raw body];fold YaE5.
erewrite(YalV _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YkF|YkF|YkF|exact L0].
erewrite(YalV _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YkF|YkF|YkF|exact L1].
erewrite(YalV _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YkF|YkF|YkF|exact L2].
erewrite(YalV _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YkF|YkF|YkF|exact L3].
erewrite(YalV _ _ _ _ _ _ a4 b4 k3 r4 k4);[|YkF|YkF|YkF|exact L4].
erewrite(YalV _ _ _ _ _ _ a5 b5 k4 r5 k5);[|YkF|YkF|YkF|exact L5].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP Yayb set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbMA.

Module QbMB.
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
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Definition six a b c d e f:=packed[a;b;c;d;e;f].
Definition YRc:=Comb[One;One;One;One;One;One].
Definition Ya9x:=Comb[One;One;One;One;One;One;One].
Definition YcJk:=six(n2w 13402431016077863595) (n2w 2210141511517208575) (n2w 7435674573564081700)
(n2w 7239337960414712511) (n2w 5412103778470702295) (n2w 1873798617647539866).
Local Opaque Yi.
Lemma YglM name body sh a b c d e f i j k l m n :
FLOOKUP Yi name=Some([(strlit "a",YRc);(strlit "b",YRc)],(body,sh)) ->
lookup_code Yi name[six a b c d e f;six i j k l m n]=
Some(body,(pair_args(strlit "a") (strlit "b") (six a b c d e f) (six i j k l m n),sh)).
Proof.
intro L;unfold lookup_code;rewrite L.
match goal with |- context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T end.
reflexivity.
Qed.
Definition Ye8u(res:option(result 64)):=res=Some TimeOut \/ exists a b c d e f,res=Some(panSem.Return(six a b c d e f)).
Definition Ye7h key:exp 64:=panLang.RStruct(List.map(Ya6r key) [0;1;2;3;4;5]).
Lemma Ylaj {F} (s:state 64 F)key a b c d e f k :
YhX s key[a;b;c;d;e;f;k] -> exists i j l m n o,eval s(Ye7h key)=Some(six i j l m n o).
Proof.
unfold YhX;intro H;cbn[Ye7h List.map Ya6r Yc9D YO3 eval extra.OPT_MMAP];rewrite H;do 6 eexists;reflexivity.
Qed.
Definition YedV:=match Yh guestFn_bls_fp_half_can with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YhMD {F} (s:state 64 F)a b c d e f :
code s=Yi -> YhX s(strlit "x") [a;b;c;d;e;f] ->
Ye8u(fst(evaluate(YedV,s))).
Proof.
intros C X;unfold YhX in X;change(FLOOKUP(locals s) (strlit "x")=Some(six a b c d e f))in X.
unfold YedV;cbn[Yh guestFn_bls_fp_half_can body].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];rewrite X,C.
assert(Decl:FLOOKUP Yi(strlit "bls_fp_add_raw")=Some([(strlit "a",YRc);(strlit "b",YRc)],(Yh guestFn_bls_fp_add_raw,Ya9x)))by(vm_compute;reflexivity).
assert(Look:lookup_code Yi(strlit "bls_fp_add_raw") [six a b c d e f;YcJk]=Some(Yh guestFn_bls_fp_add_raw,(pair_args(strlit "a") (strlit "b") (six a b c d e f)YcJk,Ya9x)))by(apply YglM,Decl).
cbn[option.OPTION_BIND];match goal with |- context[lookup_code Yi _ ?vs]=>change vs with[six a b c d e f;YcJk]end;rewrite Look.
destruct(clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set(entry:=set_locals(pair_args(strlit "a") (strlit "b") (six a b c d e f)YcJk) (dec_clock s)).
assert(A:YhX entry(strlit "a") [a;b;c;d;e;f])by
(unfold entry,YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:FLOOKUP(locals entry) (strlit "b")=Some YcJk)by(unfold entry,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YhMx entry _ _ _ _ _ _ _ _ _ _ _ _ A B)as(i & j & k & l & m & n & carry & R).
destruct(evaluate(Yh guestFn_bls_fp_add_raw,entry))as[ret u]eqn:Run;cbn[fst]in R;subst ret.
match goal with |- context[andb ?x ?y]=>change x with(bool_decide(Ya9x=Ya9x));change y with(bool_decide(Ya9x=Ya9x))end.
assert(Shape:bool_decide(Ya9x=Ya9x)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;cbn[andb].
set(st:=set_var(strlit "s") (packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u)).
assert(S:YhX st(strlit "s") [i;j;k;l;m;n;carry])by
(unfold YhX,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];match goal with |- context[eval st ?body]=>change body with(Ye7h(strlit "s"))end.
destruct(Ylaj _ _ _ _ _ _ _ _ _ S)as(u0 & u1 & u2 & u3 & u4 & u5 & Shift);rewrite Shift;right;do 6 eexists;reflexivity.
Qed.
Definition YdXb key:=panLang.Call None(strlit "bls_fp_shr1") [Var Local key]:prog 64.
Lemma Ylbl {F} (s:state 64 F)key a b c d e f :
code s=Yi -> YhX s key[a;b;c;d;e;f] ->
let res:=fst(evaluate(YdXb key,s))in
res=Some TimeOut \/ res=Some(panSem.Return(packed(half_limbs[a;b;c;d;e;f]))).
Proof.
intros C X;unfold YdXb;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];unfold YhX in X;rewrite X,C.
assert(D:FLOOKUP Yi(strlit "bls_fp_shr1")=Some([(strlit "x",YRc)],(Yh guestFn_bls_fp_shr1,YRc)))by(vm_compute;reflexivity).
assert(L:lookup_code Yi(strlit "bls_fp_shr1") [six a b c d e f]=Some(Yh guestFn_bls_fp_shr1,(FEMPTY |+ (strlit "x",six a b c d e f),YRc))).
{ unfold lookup_code;rewrite D;match goal with |- context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T end;reflexivity. }
cbn[option.OPTION_BIND];change(panSem.RStruct(List.map ValWord[a;b;c;d;e;f]))with(six a b c d e f);rewrite L;destruct(clock s=?0);[left;reflexivity|];rewrite !fix_clock_evaluate.
set(st:=set_locals(FEMPTY |+ (strlit "x",six a b c d e f)) (dec_clock s)).
assert(V:YhX st(strlit "x") [a;b;c;d;e;f])by(unfold YhX,st;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(Yh guestFn_bls_fp_shr1)with(panLang.Return Ydj9).
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];rewrite(Yf4Z _ _ _ _ _ _ _ V).
change(shape_of(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f]))))with YRc.
change(size_of_sh_with_ctxt(structs st)YRc)with 6.
assert(Sh:bool_decide(YRc=YRc)=true)by(apply bool_decide_spec;reflexivity).
change(6<=?32)with true;cbn iota;change(shape_of(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f]))))with YRc;rewrite Sh;right;reflexivity.
Qed.
Theorem YhME {F} (s:state 64 F)a b c d e f :
code s=Yi -> YhX s(strlit "x") [a;b;c;d;e;f] ->
Ye8u(fst(evaluate(Yh guestFn_bls_fp_half_can,s))).
Proof.
intros C X;change(Ye8u(fst(evaluate(Seq(If(Yaf7(strlit "x")) (YdXb(strlit "x"))panLang.Skip)YedV,s)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:exists w,eval s(Yaf7(strlit "x"))=Some(ValWord w)).
{ unfold YhX in X;cbn[Yaf7 YO3 eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as[w G];rewrite G;cbn[ValWord];destruct(negb _).
- pose proof(Ylbl s _ _ _ _ _ _ _ C X)as Half;destruct(evaluate(YdXb(strlit "x"),s))as[res u];cbn[fst]in Half.
destruct Half as[->| ->];[left;reflexivity|right;do 6 eexists;reflexivity].
- rewrite(evaluate_eqn panLang.Skip);exact(YhMD _ _ _ _ _ _ _ C X).
Qed.
End QbMB.

Module QbRl.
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
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Definition YdXD(v0:v 64):=exists a b c d e f,v0=six a b c d e f.
Definition Y7Q {F} (s:state 64 F)key:=exists a b c d e f,YhX s key[a;b;c;d;e;f].
Definition YddH key fn:prog 64:=panLang.Call(Some(Some(Local,key),None))fn[Var Local key].
Lemma Yhlm {F} (s t:state 64 F)key fn p a b c d e f out(post:v 64->Prop) :
code s=Yi -> FLOOKUP Yi fn=Some([(strlit "x",YRc)],(p,YRc)) ->
YhX s key[a;b;c;d;e;f] ->
(forall st:state 64 F,code st=Yi -> YhX st(strlit "x") [a;b;c;d;e;f] ->
let res:=fst(evaluate(p,st))in res=Some TimeOut \/ exists v0,res=Some(panSem.Return v0) /\ YdXD v0 /\ post v0) ->
evaluate(YddH key fn,s)=(out,t) -> out<>Some TimeOut ->
out=None /\ exists v0,locals t=locals s |+ (key,v0) /\ post v0.
Proof.
intros Code D A spec E nt;unfold YhX in A;change(FLOOKUP(locals s)key=Some(six a b c d e f))in A.
unfold YddH in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite A,Code in E.
assert(L:lookup_code Yi fn[six a b c d e f]=Some(p,(FEMPTY |+ (strlit "x",six a b c d e f),YRc))).
{ unfold lookup_code;rewrite D;match goal with |- context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T end;reflexivity. }
cbn[option.OPTION_BIND]in E;rewrite L in E.
destruct(clock s=?0);[injection E as <- _;contradiction|];rewrite fix_clock_evaluate in E.
set(st:=set_locals(FEMPTY |+ (strlit "x",six a b c d e f)) (dec_clock s)).
assert(X:YhX st(strlit "x") [a;b;c;d;e;f])by(unfold st,YhX;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
specialize(spec st Code X).
match type of E with context[evaluate(p,?entry)]=>change entry with st in E end.
destruct(evaluate(p,st))as[r u];cbn[fst]in spec;destruct spec as[->|(v0 & -> & (i & j & k & l & m & n & ->) & Post)];[injection E as <- _;contradiction|].
assert(S:bool_decide(shape_of(six i j k l m n)=YRc)=true)by(apply bool_decide_spec;reflexivity).
assert(V:is_valid_value s Local key(six i j k l m n)=true)by(unfold is_valid_value;cbn[lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity).
rewrite S,V in E;injection E as <- <-;split;[reflexivity|exists(six i j k l m n);split;[reflexivity|exact Post]].
Qed.
Definition YbUO key aux:=Seq(YddH key(strlit "bls_fp_shr1")) (YddH aux(strlit "bls_fp_half_can")).
Lemma YedU {F} (s t:state 64 F)key aux a b c d e f out :
key<>aux -> code s=Yi -> YhX s key[a;b;c;d;e;f] -> Y7Q s aux ->
evaluate(YbUO key aux,s)=(out,t) -> out<>Some TimeOut ->
out=None /\ YhX t key(half_limbs[a;b;c;d;e;f]) /\ Y7Q t aux /\
forall z,z<>key -> z<>aux -> FLOOKUP(locals t)z=FLOOKUP(locals s)z.
Proof.
intros Diff Code X(i & j & k & l & m & n & Aux)E nt.
unfold YbUO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YddH key(strlit "bls_fp_shr1"),s))as[r u]eqn:Run.
assert(Nr:r<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
assert(D:FLOOKUP Yi(strlit "bls_fp_shr1")=Some([(strlit "x",YRc)],(Yh guestFn_bls_fp_shr1,YRc)))by(vm_compute;reflexivity).
destruct(Yhlm s u key _ _ a b c d e f r(fun v=>v=packed(half_limbs[a;b;c;d;e;f]))Code D X)as(-> & v & Lu & ->);[|exact Run|exact Nr|].
{ intros st Cs V;change(Yh guestFn_bls_fp_shr1)with(panLang.Return Ydj9).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Yf4Z _ _ _ _ _ _ _ V).
right;eexists;split;[reflexivity|split;[do 6 eexists;reflexivity|reflexivity]]. }
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
assert(Au:YhX u aux[i;j;k;l;m;n])by(unfold YhX;rewrite Lu,FLOOKUP_UPDATE;destruct(decide _);congruence || exact Aux).
assert(H:FLOOKUP Yi(strlit "bls_fp_half_can")=Some([(strlit "x",YRc)],(Yh guestFn_bls_fp_half_can,YRc)))by(vm_compute;reflexivity).
destruct(Yhlm u t aux _ _ i j k l m n out YdXD Cu H Au)as(-> & v & Lt & i' & j' & k' & l' & m' & n' & ->);[|exact E|exact nt|].
{ intros st Cs V;destruct(YhME _ _ _ _ _ _ _ Cs V)as[Z|(p & q & h & g & x & y & Ret)];[left;exact Z|right;eexists;split;[exact Ret|split;do 6 eexists;reflexivity]]. }
split;[reflexivity|];split.
- unfold YhX;rewrite Lt,Lu,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence || reflexivity.
- split;[exists i',j',k',l',m',n';unfold YhX;rewrite Lt,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity|].
intros z K A;rewrite Lt,Lu,!FLOOKUP_UPDATE;destruct(decide _);[congruence|destruct(decide _);congruence].
Qed.
End QbRl.

Module Qb7T.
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
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QbRl QhI.
Definition Yg57(v0:v 64):=exists a b c d e f k,v0=packed[a;b;c;d;e;f;k].
Definition YcXk key:exp 64:=panLang.RStruct(List.map(YO3 key) [0;1;2;3;4;5]).
Lemma YeHY {F} (s:state 64 F)key a b c d e f k :
YhX s key[a;b;c;d;e;f;k] -> eval s(YcXk key)=Some(six a b c d e f).
Proof. unfold YhX;intro H;cbn[eval YcXk List.map extra.OPT_MMAP YO3];rewrite H;reflexivity. Qed.
Ltac seven_rows d st t w E :=
let Q:=fresh in pose proof(Yc7n(Yh d)eq_refl st t w E)as Q;
cbn[Yh d body]in Q;fold YaE5 in Q;
do 6(let lo:=fresh "lo" in let hi:=fresh "hi" in apply Ye1F in Q;destruct Q as(lo & hi & Q));
cbn[row_result eval extra.OPT_MMAP Yayb set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;do 7 eexists;reflexivity.
Lemma YkqH {F} (s t:state 64 F)d w :
(d=guestFn_bls_fp_sub_raw \/ d=guestFn_bls_fp_add_raw) ->
evaluate(Yh d,s)=(Some(panSem.Return w),t) -> Yg57 w.
Proof. intros[->| ->]E;[seven_rows guestFn_bls_fp_sub_raw s t w E|seven_rows guestFn_bls_fp_add_raw s t w E]. Qed.
Lemma YeHh table(f:mlstring) (args:list(v 64))p(ls:fmap mlstring(v 64)) (sh:panLang.shape)params(body:prog 64)shape :
FLOOKUP table f=Some(params,(body,shape)) -> lookup_code table f args=Some(p,(ls,sh)) -> p=body.
Proof. intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool;[intros[= -> _ _];reflexivity|discriminate]. Qed.
Lemma Yf47 {F} (s t:state 64 F)d f(args:list(v 64))p ls sh w :
(d=guestFn_bls_fp_sub_raw /\ f=strlit "bls_fp_sub_raw" \/ d=guestFn_bls_fp_add_raw /\ f=strlit "bls_fp_add_raw") ->
lookup_code Yi f args=Some(p,(ls,sh)) ->
evaluate(p,s)=(Some(panSem.Return w),t) -> Yg57 w.
Proof.
intros Choice L E;assert(D:FLOOKUP Yi f=Some([(strlit "a",YRc);(strlit "b",YRc)],(Yh d,Ya9x)))by(destruct Choice as[[-> ->]|[-> ->]];vm_compute;reflexivity).
rewrite(YeHh _ _ _ _ _ _ _ _ _ D L)in E;apply(YkqH s t d w);[tauto|exact E].
Qed.
Lemma YhMO {F} (s t:state 64 F)w : code s=Yi ->
evaluate(Yh guestFn_bls_fp_sub,s)=(Some(panSem.Return w),t) -> YdXD w.
Proof.
intros C Run;cbn[Yh guestFn_bls_fp_sub body]in Run.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ w eq_refl))Run)
as(args & p & ls & sh & raw & u & last & A & L & Sub & Tail & End).
rewrite C in L;destruct(Yf47 _ _ _ _ _ _ _ _ _(or_introl(conj eq_refl eq_refl))L Sub)
as(a & b & c & d & e & f & k & ->).
set(entry:=set_var(strlit "d") (packed[a;b;c;d;e;f;k]) (set_locals(locals s)u))in *.
assert(V:YhX entry(strlit "d") [a;b;c;d;e;f;k])by
(unfold entry,YhX;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;match type of Tail with context[eval entry ?x]=>change x with(YcXk(strlit "d"))in Tail end.
rewrite(YeHY _ _ _ _ _ _ _ _ _ V)in Tail;destruct(bool_decide _)in Tail;[|discriminate Tail].
match type of Tail with context[evaluate(Seq _ _,?st)]=>set(mid:=st)in * end.
match type of Tail with context[evaluate(?q,mid)]=>destruct(evaluate(q,mid))as[res final]eqn:SeqRun end;injection Tail as -> _;rename SeqRun into Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval mid _)as[[[z]| | ]|];try discriminate Tail.
destruct(negb _)in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail.
assert(T:FLOOKUP(locals mid)(strlit "t")=Some(six a b c d e f))by(unfold mid;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite T in Tail;destruct(_<=?_)in Tail;[injection Tail as <- _;do 6 eexists;reflexivity|discriminate Tail].
- rewrite(evaluate_eqn panLang.Skip)in Tail.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ w eq_refl))Tail)
as(args' & p' & ls' & sh' & sum & u' & last' & A' & L' & Add & Ret & End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C).
rewrite Cm in L';destruct(Yf47 _ _ _ _ _ _ _ _ _(or_intror(conj eq_refl eq_refl))L' Add)
as(i & j & h & l & m & n & carry & ->).
set(exit_:=set_var(strlit "s") (packed[i;j;h;l;m;n;carry]) (set_locals(locals mid)u'))in *.
assert(S:YhX exit_(strlit "s") [i;j;h;l;m;n;carry])by(unfold exit_,YhX;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;match type of Ret with context[eval exit_ ?x]=>change x with(YcXk(strlit "s"))in Ret end.
rewrite(YeHY _ _ _ _ _ _ _ _ _ S)in Ret;destruct(_<=?_)in Ret;[injection Ret as <- _;do 6 eexists;reflexivity|discriminate Ret].
Qed.
End Qb7T.

Module Qb7U.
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
Import Qhw Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Import Qcfq.
Import QcSE Qrp QAi QbMz QdG QaP Qwi.
Fixpoint prefix_length(p:prog 64) : nat := match p with
| Dec _ _ _(Seq(While _ _)_) => O
| Dec _ _ _ q | DecCall _ _ _ _ q | Seq _ q => S(prefix_length q)
| _ => O end.
Fixpoint suffix_at depth(p:prog 64) := match depth with
| O=>p | S k=>match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>suffix_at k q|_=>p end end.
Fixpoint prefix_price c depth(p:prog 64) : option N := match depth with
| O=>Some 0 | S k=>match p with
| Dec _ _ e q=>Ylp(1+operand_steps e) (prefix_price c k q)
| DecCall _ _ f _ q=>Ylp(YI p) (Yto(c f) (prefix_price c k q))
| Seq a q=>Ylp 1(Yto(YdL c a) (prefix_price c k q))
| _=>None end end.
Lemma prefix_price_sound {F} c : @Ydk F c -> forall depth p n,
prefix_price c depth p=Some n -> forall m,@Ycm F YI(suffix_at depth p)m ->
@Ycm F YI p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n Q m tail;[injection Q as <-;exact tail|].
destruct p;cbn[prefix_price]in Q;try discriminate Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as <-.
intros st r t k M E ok W.
eapply N.le_trans;[apply(Yqr m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V u o h;exact(IH p j J m tail(set_var m0 v st)o u h M).
- destruct(YdL c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:B;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as <-.
intros st r t k M E ok W;eapply N.le_trans;[refine(YGN p1 p2 a(b+m)st M _(IH p2 b B m tail)r t k E ok W)|change(1+(a+(b+m))<=1+(a+b)+m);lia].
intros o u h;exact(Ye7 c env _ _ A st o u h M).
- destruct(c _)as[a|]eqn:A,(prefix_price c depth p)as[b|]eqn:B;try discriminate Q.
injection Q as <-;intros st r t k M E ok W;eapply N.le_trans;[refine(YaNr _ _ _ _ p a(b+m)st(fun _=>True)M _ _ r t k E ok W)|lia].
+ intros ps pc rt ls L;split;[|auto];intros o u h;exact(env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M).
+ intros u ls Mu _ o z h;exact(IH p b B m tail(set_locals ls u)o z h Mu).
Qed.
Definition YbKf:=Yh guestFn_bn254_miller_raw.
Definition YdGT:=prefix_length YbKf.
Definition YjHX:=suffix_at YdGT YbKf.
Definition YcsJ:=match YjHX with
| Dec _ _ _(Seq(While _(Seq _ rest))tail)=>(rest,tail)
| _=>(panLang.Skip,panLang.Skip)end.
Definition YcYe:=strlit "i".
Definition YjHW:=let c:=YaZ YcsK in
(prefix_price c YdGT YbKf,YdL c(Seq(Ywp YcYe) (fst YcsJ)),YdL c(snd YcsJ)).
Example checked_miller_prices : YjHW=(Some 2490310462783528675460,Some 4087471791454312847289541034237381046874968,Some 1729314988692209284054435833330452422928999).
Proof. vm_compute;reflexivity. Qed.
Definition YeJQ:=263327509641768231510587552334985622951602674.
Local Opaque YdL prefix_price YcgL YaZ.
Theorem YjHV {F}: @Ycm F YI YbKf YeJQ.
Proof.
pose proof(f_equal(fun v:option N*option N*option N=>fst(fst v))checked_miller_prices)as P.
pose proof(f_equal(fun v:option N*option N*option N=>snd(fst v))checked_miller_prices)as B.
pose proof(f_equal(@snd(option N*option N) (option N))checked_miller_prices)as T.
change(prefix_price(YaZ YcsK)YdGT YbKf=Some 2490310462783528675460)in P.
assert(env:@Ydk F(YaZ YcsK))by
(apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)),YcJq).
apply(@prefix_price_sound F _ env YdGT YbKf _ P(2+(1+((4+(4+4087471791454312847289541034237381046874968)*64)+1729314988692209284054435833330452422928999)))).
change(@Ycm F YI
(Dec YcYe One(panLang.Const(n2w 64)) (Seq(While(positive_guard YcYe) (Seq(Ywp YcYe) (fst YcsJ))) (snd YcsJ))) (2+(1+((4+(4+4087471791454312847289541034237381046874968)*64)+1729314988692209284054435833330452422928999)))).
apply(YeF2 YcYe One(n2w 64) (fst YcsJ) (snd YcsJ)4087471791454312847289541034237381046874968 1729314988692209284054435833330452422928999).
- vm_compute;reflexivity.
- exact(Ye7 _ env _ _ B).
- exact(Ye7 _ env _ _ T).
Qed.
Definition YePU:=YcYf |+ (strlit "bn254_miller_raw",YeJQ).
Local Opaque YcYf.
Theorem Yj5G {F} : @Ydk F(YaZ YePU).
Proof.
apply(YmI YcYf(strlit "bn254_miller_raw")
(List.map(fun k=>(strlit k,One)) ["fnum";"fden";"Q";"P"])YbKf One YeJQ).
- exact YjHY.
- unfold YbKf. vm_compute;reflexivity.
- exact YjHV.
Qed.
End Qb7U.

Module QatT.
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

Import QaeZ Qaiy QhI.
Definition small_word v bound:=exists w:word 64,v=ValWord w /\ w2n w<=bound.
Lemma Yfvc {F} (s t:state 64 F)args p ls sh v : code s=Yi ->
lookup_code(code s) (strlit "bit_length64")args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) -> small_word v 64.
Proof.
intros C L E;unfold lookup_code in L;rewrite C in L.
assert(D:FLOOKUP Yi(strlit "bit_length64")=Some([(nx,One)],(Yh guestFn_bit_length64,One)))by(vm_compute;reflexivity).
rewrite D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk eqn:Check in L end;[|discriminate L].
injection L as P LS Sh;subst p ls sh.
apply Bool.andb_true_iff in Check as[_ Check];apply bool_decide_spec in Check.
destruct args as[|x[|y more]];try solve[inversion Check|inversion Check;subst;match goal with H:list.LIST_REL _[] (_::_) |- _ => inversion H end].
inversion Check as[|a b xs ys Fe R];subst;cbn in Fe;destruct x as[[x]| | ];try discriminate Fe.
refine(YhKo _ _ x _ _ E).
change(FLOOKUP(FEMPTY |+ (nx,ValWord x))nx=Some(ValWord x));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YeEV key offset:prog 64:=panLang.Return(Op Add[panLang.Const(n2w offset);Var Local key]).
Definition YeEX key e offset:=DecCall key One(strlit "bit_length64") [e] (YeEV key offset).
Lemma Yjsc {F} key e offset(s t:state 64 F)r:code s=Yi -> offset<=192 ->
evaluate(YeEX key e offset,s)=(r,t) -> r<>None /\ (forall v,r=Some(panSem.Return v) -> small_word v 256).
Proof.
intros C Cap E;split.
- intro Z;subst r;destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & u & last & A & L & Run & Tail & End).
unfold YeEV in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;destruct(eval _ _)in Tail;[destruct(_<=?_)in Tail|];discriminate.
- intros v ->;destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args & p & ls & sh & ret & u & last & A & L & Run & Tail & End).
destruct(Yfvc _ _ _ _ _ _ _ C L Run)as(w & -> & Small).
unfold YeEV in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;destruct(decide(key=key));[|congruence].
change((Some(panSem.Return(ValWord(n2w offset+(w+n2w 0))%w)),empty_locals(set_var key(ValWord w) (set_locals(locals s)u)))=(Some(panSem.Return v),last))in Tail.
injection Tail as <- _;eexists;split;[reflexivity|rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite !N.mod_small by lia;lia].
Qed.
Definition YcV3 key e offset tail:=Seq(If(Cmp NotEqual e(panLang.Const(n2w 0))) (YeEX key e offset)panLang.Skip)tail.
Lemma Yjse {F} key e offset tail(s t:state 64 F)v :
code s=Yi -> offset<=192 ->
(evaluate(tail,s)=(Some(panSem.Return v),t) -> small_word v 256) ->
evaluate(YcV3 key e offset tail,s)=(Some(panSem.Return v),t) -> small_word v 256.
Proof.
intros C Cap Next E;unfold YcV3 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp NotEqual _ _))as[[[w]| | ]|];try discriminate E;destruct(negb _)in E.
- destruct(evaluate(YeEX key e offset,s))as[out u]eqn:B;destruct(Yjsc _ _ _ _ _ _ C Cap B)as[NZ Post].
destruct out as[r|];[injection E as -> _;exact(Post _ eq_refl)|contradiction].
- rewrite(evaluate_eqn panLang.Skip)in E;exact(Next E).
Qed.
Lemma YlvP {F} e(s t:state 64 F)v : code s=Yi ->
evaluate(panLang.Call None(strlit "bit_length64") [e],s)=(Some(panSem.Return v),t) -> small_word v 256.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[args|];[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate|];injection E as -> _.
destruct(Yfvc s u args p ls sh v C L Run)as(w & -> & W);exists w;split;[reflexivity|lia].
Qed.
Theorem Yhlh {F} (s t:state 64 F)v : code s=Yi ->
evaluate(Yh guestFn_u256_bit_length,s)=(Some(panSem.Return v),t) -> small_word v 256.
Proof.
intro C;let field:=fun k=>constr:(YO3(strlit "a")k)in
let d3:=field constr:(3)in let d2:=field constr:(2)in let d1:=field constr:(1)in let d0:=field constr:(0)in
change(Yh guestFn_u256_bit_length)with(YcV3(strlit "n3")d3 192
(YcV3(strlit "n2")d2 128(YcV3(strlit "n1")d1 64(panLang.Call None(strlit "bit_length64") [d0])))).
do 3(apply Yjse;[exact C|lia|]);apply YlvP,C.
Qed.
End QatT.

Module QaAJ.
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
Import Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Import Qcfq.
Import QcSE QbMz QdG QaP Qwi.
Import Qb7T QeT Qb7U QatT Qdz Qd3 QU Qb3 Qay QaH Qrp QAi Qhw QQ.
Import lemmas.
Import asm.
Definition Ye4w:=Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "len")):exp 64.
Definition Yb30:=Yh guestFn_ecp_mul.
Definition YgqL:=suffix_at 6 Yb30.
Definition YbKq:=match YgqL with DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)tail))=>(b,tail)|_=>(panLang.Skip,panLang.Skip)end.
Definition YeKt:=While Ye4w(fst YbKq).
Lemma YkZ8 {F} b price(len:word 64):
nested_stride(strlit "i")b=Some 1 -> nested_stride(strlit "len")b=Some 0 ->
@Ycm F YI b price -> w2n len<=256 ->
let loop:=While Ye4w b in forall(s:state 64 F),mapped s ->Ya s(strlit "len")len ->
Qdx.YbV s loop(YI loop+(YI loop+price)*256).
Proof.
intros I L Pay Cap loop s M H r t k E ok W.
set(rank:=fun st:state 64 F=>w2n len-Yuf w2n st(strlit "i")).
eapply N.le_trans with(m:=YI loop+(YI loop+price)*rank s).
- eapply(YnI YI Ye4w b(fun st j=>mapped st /\ Ya st(strlit "len")len /\ j=rank st)price);[|exact(conj M(conj H eq_refl))|exact E|exact ok|exact W].
intros st j v z u(Map & Len & ->)G NZ Clock Run nt;split;[intro h;exact(Pay(dec_clock st)_ _ h Map Run nt)|].
destruct(lower_true _ _ _ _ G NZ)as(w & upper & Wi & Lu & Lt).
change(eval st(Var Local(strlit "len"))=Some(ValWord upper))in Lu;cbn[eval]in Lu;unfold Ya in Len;rewrite Len in Lu;injection Lu as <-.
assert(P:0<rank st)by(unfold rank;rewrite(YvB _ _ _ _ Wi);lia).
destruct z as[z|];[destruct z|];try exact P.
1:{ pose proof(YhS _ _ _ I(dec_clock st)w Wi)as Bad;rewrite Run in Bad;contradiction. }
pose proof(YhS _ _ _ I(dec_clock st)w Wi)as New;
pose proof(YhS _ _ _ L(dec_clock st)len Len)as Keep;rewrite Run in New,Keep;rewrite(proj1 WORD_ADD_0)in Keep;
exists(rank u);split;[unfold rank;rewrite(YvB _ _ _ _ Wi),(YvB _ _ _ _ New);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(change(w2n w+1<18446744073709551616);lia);lia|split;[exact(YP _ _ _ _ Run Map)|auto]].
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Definition YgqK c:=(prefix_price c 6 Yb30,c(strlit "u256_bit_length"),YdL c(fst YbKq),YdL c(snd YbKq)).
Definition YdHc c:=match YgqK c with(Some pre,Some call,Some each,Some tail)=>
let loop:=YI YeKt in Some(pre+(YI YgqL+(call+(2+(1+((loop+(loop+each)*256)+tail))))))|_=>None end.
Lemma YjKB {F} c n:@Ydk F c -> YdHc c=Some n -> @Ycm F YI Yb30 n.
Proof.
intros env;unfold YdHc,YgqK;destruct(prefix_price c 6 Yb30)as[pre|]eqn:P;[|discriminate]. destruct(c(strlit "u256_bit_length"))as[call|]eqn:C;[|discriminate]. destruct(YdL c(fst YbKq))as[each|]eqn:B;[|discriminate]. destruct(YdL c(snd YbKq))as[tail|]eqn:T;[|discriminate].
intros[= <-];apply(@prefix_price_sound F _ env 6 Yb30 _ P).
intros s r t k M;change(suffix_at 6 Yb30)with(DecCall(strlit "len")One(strlit "u256_bit_length") [Var Local(strlit "n")] (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq YeKt(snd YbKq)))).
refine(YcAE s _ _ _ _ _ call _ M _ r t k).
intros args p ls sh A L entry;assert(D:FLOOKUP Yi(strlit "u256_bit_length")=Some([(strlit "a",YgM)],(Yh guestFn_u256_bit_length,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in L;pose proof(YeHh _ _ _ _ _ _ _ _ _ D L)as Eq;subst p.
split;[intros o u h;exact(env _ _ _ _ _ D C entry o u h M)|].
intros v u Run;destruct(Yhlh entry u v(proj1 M)Run)as(len & -> & Cap).
set(st:=set_var(strlit "len") (ValWord len) (set_locals(locals s)u)).
intros o z h U good H;refine(Yqr _ _ _ _ _ _ _ _ _ _ U good H);intros i Init last out j;injection Init as <-.
set(mid:=set_var(strlit "i") (ValWord(n2w 0))st).
assert(Mm:mapped mid)by exact(YP _ entry u _ Run M).
apply(YGN YeKt(snd YbKq)_ tail mid Mm);[|exact(@Ye7 F _ env _ _ T)].
apply(YkZ8(fst YbKq)each len eq_refl eq_refl(@Ye7 F _ env _ _ B)Cap mid Mm).
unfold mid,st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yg1b:=523196389306152043533814837175263885871348626.
Example checked_scalar_work:YdHc(YaZ YcsK)=Some Yg1b.
Proof. vm_compute;reflexivity. Qed.
Definition YGL:=YePU |+ (strlit "ecp_mul",Yg1b).
Local Opaque YdHc YdL YaZ YcgL YcYf.
Lemma Yalc {F}:@Ydk F(YaZ YGL).
Proof.
assert(D:FLOOKUP Yi(strlit "ecp_mul")=Some([(strlit "fld",One);(strlit "out",One);(strlit "pt",One);(strlit "n",YgM)],(Yb30,One)))by(vm_compute;reflexivity).
assert(Env:@Ydk F(YaZ YcsK))by(apply(YoB YtH(fun m=>@Ydk F(YaZ m)) (@YIh F)),YcJq).
exact(@YmI F YePU _ _ _ _ _ Yj5G D(@YjKB F _ _ Env checked_scalar_work)).
Qed.
End QaAJ.

Module QaxK.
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
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QYr QaAJ QqD Qb6 Qb3 Qay QaH Qdx QQ Qdn QcE.





Definition YcOQ {F} (s:state 64 F)dst src qbase n lead inverse :=
mapped s /\ Ya s(strlit "r0")dst /\ Ya s(strlit "r1")src /\ Ya s(strlit "q")qbase /\
Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse /\
YuR s src n lead /\ YPM s dst /\ YPM s src /\ YxS s dst.
Definition YbFU {F} (s:state 64 F)dst fuel :=
(fuel=0 /\ Ya s(strlit "d0") (n2w 0-n2w 1)%w) \/
exists d,d<13 /\ fuel=d+1 /\ Ya s(strlit "d0") (n2w d) /\ YT8 s dst(d+1).
Lemma YixC {F} (s:state 64 F)dst fuel n flag : n<13 -> YbFU s dst fuel ->
Ya s(strlit "d1") (n2w n) -> eval s YO4=Some(ValWord flag) -> flag<>n2w 0 ->
exists d,n<=d<13 /\ fuel=d+1 /\ Ya s(strlit "d0") (n2w d) /\ YT8 s dst(d+1).
Proof.
intros Nn Pos Nw G NZ;cbn[YO4 eval]in G;rewrite Nw in G.
destruct Pos as[(_ & Dw)|(d & D & Rank & Dw & High)];rewrite Dw in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs in G.
- change(Zs(n2w 0-n2w 1:word 64)%w)with(-1)%Z in G.
unfold Zs in G;rewrite w2n_n2w,N.mod_small in G by(change(n<18446744073709551616);lia).
destruct(N.leb_spec(INT_MIN 64)n);[change(9223372036854775808<=n)in H;lia|].
destruct(Z.ltb_spec(-1) (Z.of_N n));[injection G as <-;contradiction|lia].
- unfold Zs in G;rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 d);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N d) (Z.of_N n));[injection G as <-;contradiction|exists d;repeat split;assumption || lia].
Qed.
End QaxK.

Module QA7.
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
Import QdQ Qa1B Qhw QaMD QJw.
Import QaY Qa1C Qvj QfI Qag QaC QaYr Qg1 Qcv.
Import QaGN Q9g QaHf.
Import QaGO Qa7 Qd3.
Import QaX QadL QaP QcE Qf2.
Import QaHg QZ.
Import QED QaFx QbbA Qbje QaVM QaYp Qa6n Qbbz.
Import byte alignment.
Import QaDf QYp.
Import QYU.

Import QYg Qav.
Import QYq QaJ.
Import QYr QaAJ QqD Qb6 Qb3 Qay QaH Qdx QQ Qdn QcE.
Import QaxK QmE QAi QdG.
Import QcBo.
Definition YfbV:=option_map(fun body=>let g:=YI YaR7 in
2+(1+((g+(g+body)*13)+2))) (YdL(YaZ Ydv9) (snd YIU)).
Lemma YhOI {F} (s:state 64 F)n body :
@Ycm F YI(snd YIU)body -> mapped s ->
Ya s(strlit "db") (n2w n) -> Ya s(strlit "i") (n2w 0) -> n<13 ->
Qdx.YbV s YaR7
(YI YaR7+(YI YaR7+body)*13).
Proof.
intros Paid M Db I Cap r t k E Nt W.
set(P:=fun(st:state 64 F)fuel=>mapped st /\ Ya st(strlit "db") (n2w n) /\
exists i,i<=n+1 /\ Ya st(strlit "i") (n2w i) /\ fuel=n+1-i).
eapply N.le_trans with(m:=YI YaR7+(YI YaR7+body)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
eapply(YnI YI(fst YIU) (snd YIU)P body);[|split;[exact M|split;[exact Db|exists 0;repeat split;assumption || lia]]|exact E|exact Nt|exact W].
intros st fuel flag out u(Ms & D & i & Room & Id & ->)G NZ Live Run Good.
rewrite(Yhd4 st n i D Id Cap ltac:(lia))in G;destruct(N.leb_spec i n)as[Active|Over];[|injection G as <-;contradiction].
split;[intros h H;exact(Paid(dec_clock st)out u h Ms Run Good H)|].
destruct out as[res|];[destruct res;try lia;exfalso;exact(Yih(snd YIU)eq_refl(dec_clock st)u _ Run)|].
exists(n+1-(i+1));split;[lia|split;[exact(YP _ _ _ _ Run Ms)|]].
split;[unfold Ya;rewrite(Ybl(strlit "db") (snd YIU)eq_refl _ _ _ Run Logic.I);exact D|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhS(strlit "i") (snd YIU)1 eq_refl(dec_clock st) (n2w i)Id)as Next;rewrite Run in Next;rewrite <-word_add_n2w;exact Next.
Qed.
Theorem YhOJ {F} (s:state 64 F)n price : YfbV=Some price ->
mapped s -> Ya s(strlit "db") (n2w n) -> n<13 ->
Qdx.YbV s(Yh guestFn_fq_poly_submul)price.
Proof.
unfold YfbV;destruct(YdL _ _)as[b|]eqn:B;[|discriminate];intros[= <-]M Db Cap.
set(cost:=YI YaR7+(YI YaR7+b)*13).
refine(Ybcv(strlit "i")One(panLang.Const(n2w 0)) (Seq YaR7(panLang.Return(panLang.Const(n2w 0))))s(1+(cost+2))_).
intros v[= <-]_;apply YGN;[exact M| |].
- apply(YhOI(set_var(strlit "i") (ValWord(n2w 0))s)n b(@Ye7 F _ Yeuo _ b B)M);[| |exact Cap];unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- exact(@Ye7 F YvA Yy7(panLang.Return(panLang.Const(n2w 0)))2 eq_refl).
Qed.
Example checked_bounded_submul:YfbV=Some 44027.
Proof. vm_compute;reflexivity. Qed.
Lemma YaGI {F} (s:state 64 F)f args price :
(forall vs p ls sh,extra.OPT_MMAP(eval s)args=Some vs -> lookup_code(code s)f vs=Some(p,(ls,sh)) ->
Qdx.YbV(set_locals ls(dec_clock s))p price) ->
let call:prog 64:=panLang.Call(Some(None,None))f args in Qdx.YbV s call(YI call+price).
Proof.
intros Bound call r t k E Nt W;unfold call in E,W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as <-;change(YI call+0<=YI call+price);lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as <-;change(YI call+0<=YI call+price);lia];destruct(clock s=?0);[injection W as <-;change(YI call+0<=YI call+price);lia|].
rewrite fix_clock_evaluate in E;set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[out u]eqn:R;assert(Ok:out<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI p entry)as[h H];rewrite H in W.
pose proof(Bound _ _ _ _ eq_refl L out u h R Ok H)as Cost.
destruct out as[res|];[destruct res|];injection W as <-;change(YI call+(h+0)<=YI call+price);lia.
Qed.
Lemma Ylql {F} (s:state 64 F)n : mapped s -> n<13 -> Ya s(strlit "d1") (n2w n) ->
Qdx.YbV s Yb6v(YI Yb6v+44027).
Proof.
intros M Cap D1;apply YaGI;intros vs p ls sh A L.
cbn[extra.OPT_MMAP]in A.
change(eval s(Var Local(strlit "d1")))with(FLOOKUP(locals s)(strlit "d1"))in A;rewrite D1 in A.
destruct(eval s(Var Local(strlit "r0"))), (eval s(Var Local(strlit "r1"))), (eval s(Var Local(strlit "cf"))), (eval s(Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")]));try discriminate A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",YgM);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(YhOJ _ n _ checked_bounded_submul);[exact M|reflexivity|exact Cap].
Qed.
End QA7.

Module QcW.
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
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Definition Ybgd :=
match YaBd with DecCall _ _ _ _(Seq _ stores)=>stores|_=>panLang.Skip end.
Definition Yiq {F} (s:state 64 F)rec parent previous kind msg :=
memory s rec=panSem.Word parent /\ Yj s rec 8=panSem.Word previous /\
Yj s rec 16=panSem.Word kind /\ Yj s rec 40=panSem.Word msg.
Definition record_store offset(e:exp 64) :=
Store(QU.increment(strlit "rec") (n2w offset))e.
Lemma Ybjw {F} offset e tail(s t:state 64 F)ret rec w :
Ya s(strlit "rec")rec -> eval s e=Some(ValWord w) ->
evaluate(Seq(record_store offset e)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ Yj u rec offset=panSem.Word w /\
(forall x,x<>(rec+n2w offset)%w -> memory u x=memory s x) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Rec V E;destruct(YcM _ _ _ _ _ _ E)as(u & W & Run).
destruct(YbE _ _ _ _ _ _(QU.Ybc s _ _(n2w offset)Rec)V W)as(_ & Stored & Other).
destruct(Ybi _ _ _ _ W)as(L & G);exists u;auto.
Qed.
Lemma YbkU {F} name key tail(s t:state 64 F)w ret :
Ya s key w ->
evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(panSem.Return ret),t) ->
evaluate(tail,set_global name(ValWord w)s)=(Some(panSem.Return ret),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite K in E;destruct(is_valid_value _ _ _ _)in E;[exact E|discriminate E].
Qed.
Theorem Ygb9 {F} (s t:state 64 F)rec parent previous child kind msg ret :
Ya s(strlit "rec")rec -> Ya s(strlit "parent")parent ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord previous) ->
Ya s(strlit "child")child -> Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Ybgd,s)=(Some(panSem.Return ret),t) ->
ret=ValWord child /\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ Yiq t rec parent previous kind msg.
Proof.
intros Rec P Prev Child K M E.
destruct(Ybjw 0(Var Local(strlit "parent"))_ s t ret rec parent Rec P E)
as(u & L0 & G0 & W0 & O0 & E1).
assert(Ru:Ya u(strlit "rec")rec)by(unfold Ya;rewrite L0;exact Rec).
assert(PrevU:eval u(Var Global(strlit "cur_cont"))=Some(ValWord previous))by
(change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct(Ybjw 8 _ _ u t ret rec previous Ru PrevU E1)as(v & L1 & G1 & W1 & O1 & E2).
assert(Rv:Ya v(strlit "rec")rec)by(unfold Ya;rewrite L1;exact Ru).
assert(Kv:eval v(Var Local(strlit "kind"))=Some(ValWord kind))by
(unfold Ya in K;cbn[eval];rewrite L1,L0;exact K).
destruct(Ybjw 16 _ _ v t ret rec kind Rv Kv E2)as(z & L2 & G2 & W2 & O2 & E3).
assert(Rz:Ya z(strlit "rec")rec)by(unfold Ya;rewrite L2;exact Rv).
assert(Mz:eval z(Var Local(strlit "msg"))=Some(ValWord msg))by
(cbn[eval];rewrite L2,L1,L0;exact M).
destruct(Ybjw 40 _ _ z t ret rec msg Rz Mz E3)as(a & L3 & G3 & W3 & O3 & E4).
assert(Ca:Ya a(strlit "child")child)by(unfold Ya;rewrite L3,L2,L1,L0;exact Child).
assert(Ra:Ya a(strlit "rec")rec)by(unfold Ya;rewrite L3;exact Rz).
apply(YbkU _ _ _ _ _ _ _ Ca)in E4;apply(YbkU _ _ _(set_global(strlit "ev") (ValWord child)a)_ _ _ Ra)in E4.
rewrite evaluate_eqn in E4;cbn[evaluate_body eval set_global set_globals locals]in E4;rewrite Ca in E4.
destruct(_<=?_)in E4;[injection E4 as <- <-|discriminate E4].
split;[reflexivity|];cbn[empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
change(Yiq a rec parent previous kind msg);unfold Yiq,Yj in *.
rewrite <-(proj1 WORD_ADD_0 rec)at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.

Definition YpE {F} (s:state 64 F) :=
exists prev,FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord prev).
Lemma Yai4 {F} p(s t:state 64 F)r :
YpE s -> evaluate(p,s)=(r,t) -> YpE t.
Proof.
intros(prev & P)E;destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj E P))as([[w]|fs|name fs] & G & Sh);try discriminate Sh;exists w;exact G.
Qed.
Lemma Ygt5 {F} (s t:state 64 F)key f args tail ret :
YpE s ->
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists w(entry last:state 64 F),locals entry=locals s |+ (key,ValWord w) /\
YpE entry /\ evaluate(tail,entry)=(Some(panSem.Return ret),last) /\
memory t=memory last /\ globals t=globals last.
Proof.
intros Cont E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];try discriminate E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|];try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct(_ && _)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as[OneVal _];apply bool_decide_spec in OneVal.
destruct v as[[w]|fs|name fs];try discriminate OneVal.
destruct(evaluate(tail,_))as[o last]eqn:Tail;injection E as -> <-.
exists w,(set_var key(ValWord w) (set_locals(locals s)u)),last.
split;[reflexivity|];split;[change(YpE u);eapply Yai4;[|exact Call];exact Cont|auto].
Qed.
Theorem Yarc {F} (s t:state 64 F)parent kind msg ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec previous,ret=ValWord child /\
FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ Yiq t rec parent previous kind msg.
Proof.
intros Ev Cont K M E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & z & Parent & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Parent;rewrite Ev in Parent;injection Parent as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(Ygt5 start z _ _ _ _ _ Cont Body)as(child & u & v & Lu & Cu & Call & Mv & Gv).
destruct(Ygt5 _ _ _ _ _ _ _ Cu Call)as(rec & a & b & La & Ca & Clear & Mb & Gb).
rewrite evaluate_eqn in Clear;cbn[evaluate_body]in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context[evaluate(?p,a)]=>destruct(evaluate(p,a))as[[r|]d]eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact(YlT p eq_refl _ _ _ Zero)end. }
destruct(YxW _ _ _ _ Zero)as(Ld & _).
destruct(Yai4 _ _ _ _ Ca Zero)as(prev & Current).
assert(D:forall key,FLOOKUP(locals d)key=FLOOKUP(((locals start |+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec)))key)
by(intro key;rewrite Ld,La,Lu;reflexivity).
destruct(Ygb9 d b rec parent prev child kind msg ret)as(-> & EvB & RecB & Link);
try exact Current;try exact Clear;
try solve[unfold Ya;rewrite D;unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[reflexivity|exact K|exact M]].
exists child,rec,prev;split;[reflexivity|];cbn[set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold Yiq,Yj in *;cbn[set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End QcW.

Module Qow.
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
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Fixpoint drop_declarations(n:nat) (p:prog 64) :=
match n,p with S k,Dec _ _ _ q=>drop_declarations k q | _,_=>p end.
Definition YdO :=
match drop_declarations 11(Yh guestFn_finish_child)with
| Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YdPq i:=panLang.Load One(QU.increment(strlit "rec") (n2w i)).
Lemma YDy {F} (s:state 64 F)rec i w v :
Ya s(strlit "rec")rec -> Yj s rec i=panSem.Word w ->
eval s(YdPq i)=Some v -> v=ValWord w.
Proof.
intros R M E;unfold YdPq in E;cbn[eval]in E;rewrite(QU.Ybc s _ _ _ R)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yj in M;rewrite M in E;injection E as <-;reflexivity.
Qed.
Lemma YckC {F} key sh e q(s t:state 64 F)v :
evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\ evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\ memory t=memory u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & ->);exists x,u;auto. Qed.
Theorem YlU4 {F} (s t:state 64 F)child rec parent previous kind msg ret :
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child /\ Ya u(strlit "kind")kind /\
Ya u(strlit "msg")msg /\ memory u=memory s /\
evaluate(YdO,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\
code u=code s /\ memaddrs u=memaddrs s /\
(forall flag,Yj s rec 64=panSem.Word flag -> Ya u(strlit "new_account_charged")flag).
Proof.
intros Rec Child(Parent & Prev & Kind & Msg)NotCreate E.
destruct(YckC _ _ _ _ _ _ _ E)as(r & z & R & Body & M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(YckC _ _ _ _ _ _ _ Body)as(c & z' & C & Body' & M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YckC _ _ _ _ _ _ _ E)as(val & z & V & T & Mem);
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YckC _ _ _ _ _ _ _ Body')as(refund & rz & ReadRefund & RefundBody & RM).
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YckC _ _ _ _ _ _ _ Body')as(val & z & _ & T & Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind")kind /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body';cbn[evaluate_body]in Body'.
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
rewrite Skip in Body';change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body';cbn iota in Body';rewrite(evaluate_eqn panLang.Skip)in Body'.
apply(YbkU _ _ _ entry _ _ _ P)in Body'.
set(pstate:=set_global(strlit "ev") (ValWord parent)entry)in *.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YDy pstate rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>exists st,last end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold pstate,entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End Qow.

Module QcZ.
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
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY.

Lemma YeC {F} (s:state 64 F)ev offset w :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
memaddrs s(ev+n2w offset)%w -> Yj s ev offset=panSem.Word w ->
eval s(Yf3 offset)=Some(ValWord w).
Proof.
intros G D M;unfold Yj in M;unfold Yf3,Ya7;cbn[eval];rewrite(Ydy s _ _ _ G).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
End QcZ.

Module Qgn.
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
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow QcZ.
Import Qdr Qa5 QaH QdG Qag.
Definition YeB(i:N):exp 64:=panLang.Load One(QU.increment(strlit "t") (n2w i)).
Definition YRj:=match Yh guestFn_htab_truncate with
| Dec _ _ _(Seq loop _) =>loop | _=>panLang.Skip end.
Definition YLK:=Cmp Lower(Var Local(strlit "n")) (YeB 24).
Definition truncate_body:=match YRj with While _ b=>b|_=>panLang.Skip end.
Lemma Ydch {F} (s:state 64 F)tab current :
Ya s(strlit "t")tab -> memaddrs s(tab+n2w 24)%w ->
Yj s tab 24=panSem.Word current -> eval s(YeB 24)=Some(ValWord current).
Proof.
intros T D M;unfold Yj in M;unfold YeB;cbn[eval];rewrite(Ybc _ _ _ _ T).
cbn[mem_load mem_load_f ValWord is_wf_shape];destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.



Definition YT1(table_field count_field:N):prog 64 :=
Call(Some(None,None)) (strlit "htab_truncate") [Ykx table_field;Ykx count_field].
Definition YOB {F} (s:state 64 F)child ti ni :=
exists tab saved current,Yj s child ti=panSem.Word tab /\ Yj s child ni=panSem.Word saved /\
Yj s tab 24=panSem.Word current /\ memaddrs s(tab+n2w 24)%w /\ w2n current<=w2n saved.
Lemma YlB4 {F} (s t:state 64 F)child ti ni :
memory t=memory s -> memaddrs t=memaddrs s -> YOB s child ti ni -> YOB t child ti ni.
Proof. intros M D;unfold YOB,Yj;rewrite M,D;auto. Qed.
End Qgn.

Module QmM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Yag5 {F} p:=@Yb6R F _(fun s=>s)p.
Lemma Ydwg {F} key sh e p : @Yag5 F p -> @Yag5 F(Dec key sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try(injection E as <- <-;reflexivity).
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(P(set_var key v s)u o C B).
Qed.
Lemma Yf0y {F} p q : @Yag5 F p -> @Yag5 F q -> @Yag5 F(Seq p q).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[out|]u]eqn:P;[injection E as <- <-;exact(A _ _ _ C P)|].
exact(eq_trans(B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ P)C)E) (A _ _ _ C P)).
Qed.
Lemma YiPP {F} e p q : @Yag5 F p -> @Yag5 F q -> @Yag5 F(If e p q).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]|xs|nm xs]|];try(injection E as <- <-;reflexivity).
destruct(negb _)in E;[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma YiPC {F}:@Yag5 F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity. Qed.
Lemma YIJ {F} p:Ylk(fun _=>false)p=true -> @Yag5 F p.
Proof. intro Q;exact(@YBX F(state 64 F) (fun s=>s) (fun _=>false) (fun _ bad=>False_rect _(Bool.diff_false_true bad))p Q). Qed.
Lemma YzV {F}:@Yag5 F(Yh guestFn_htab_find_leaf).
Proof. apply Ydwg,Ydwg,Ydwg,Yf0y;[|apply YIJ;reflexivity].
refine(@YcdL F(state 64 F) (fun s=>s)_ _ _);apply Ydwg,Yf0y;[apply YiPP;[apply YiPC|]|];apply YIJ;reflexivity. Qed.
Lemma YZc {F}:@Yag5 F(Yh guestFn_memeq).
Proof. apply YIJ;reflexivity. Qed.
Fixpoint one_return(q:prog 64):bool:=match q with
| Seq a b | If _ a b=>one_return a && one_return b
| Dec _ _ _ b =>one_return b
| Store _ _ | Assign Local _ _ | panLang.Skip=>true
| panLang.Return(panLang.Const w)=>bool_decide(w=n2w 1)
| _=>false end.
Lemma YjQ6 {F} p:one_return p=true -> forall(s t:state 64 F)v,
evaluate(p,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
induction p;intros Q s' t' rv E;cbn[one_return]in Q;try discriminate Q;
try solve[exfalso;exact(YlT _ eq_refl _ _ _ E)].
- rewrite evaluate_eqn in E;discriminate E.
- destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & V & Run & _);eapply IHp;eassumption.
- destruct v;try discriminate Q;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval _ _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- exfalso;exact(YlT(Store e e0)eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s'))as[[out|]u]eqn:Run;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s' e)as[[[w]|xs|nm xs]|];try discriminate E;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct e;try discriminate Q;apply bool_decide_spec in Q;subst;apply Yuw in E;injection E as <-;reflexivity.
Qed.

Definition Yb3T {F} (p:prog 64):=forall(s t:state 64 F)v,code s=Yi ->
evaluate(p,s)=(Some(panSem.Return v),t) -> v<>ValWord(n2w 1) -> Yl t=Yl s.
Lemma YeJV {F} k sh e p : @Yb3T F p -> @Yb3T F(Dec k sh e p).
Proof.
intros P s t v C E Miss;destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & _ & Run & ->).
exact(P(set_var k x s)u v C Run Miss).
Qed.
Lemma YgpF {F} key sh f args tail params body rt :
FLOOKUP Yi f=Some(params,(body,rt)) -> @Yag5 F body ->
@Yb3T F tail -> @Yb3T F(DecCall key sh f args tail).
Proof.
intros D Pure P s t v C E Miss.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & shape & rv & u & last & _ & L & B & Tail & ->).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
exact(eq_trans(P entry last v(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Tail Miss)
(Pure(set_locals _(dec_clock s))u _ C B)).
Qed.
Lemma YgpH {F} p q:@Yag5 F p -> @Yb3T F q -> @Yb3T F(Seq p q).
Proof.
intros Pure Q s t v C E Miss;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(Pure _ _ _ C B)|].
exact(eq_trans(Q u t v(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E Miss) (Pure s u _ C B)).
Qed.
Theorem Ya07 {F}:@Yb3T F(Yh guestFn_htab_del).
Proof.
apply YeJV,YeJV.
eapply YgpF;[|apply YzV|];[vm_compute;reflexivity|].
apply YgpH;[apply YIJ;reflexivity|apply YeJV].
eapply YgpF;[|apply YZc|];[vm_compute;reflexivity|].
apply YgpH;[apply YIJ;reflexivity|].
intros s t v C E Miss;exfalso;apply Miss;eapply YjQ6;[|exact E];vm_compute;reflexivity.
Qed.

Lemma YcED {F} key v(s u:state 64 F):
locals u=locals(set_var key v s) -> locals(YcP s u key)=locals s.
Proof.
intro Eq;unfold YcP;cbn[locals set_locals];rewrite Eq;apply fmap_eq_flookup;intro k.
rewrite FLOOKUP_pan_res_var_thm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
repeat destruct(decide _);congruence.
Qed.
Lemma YaYU {F} (s t:state 64 F):locals t=locals s -> Yl t=Yl s -> t=set_clock(clock t)s.
Proof. destruct s,t;cbn[panSem.locals panSem.clock Yl set_locals set_clock];intros L H;injection H;intros;subst;reflexivity. Qed.
Definition YfNK {F} (s t:state 64 F)rv:=exists(args:list(panSem.v 64))ls sh(entry last:state 64 F),
lookup_code(code s) (strlit "htab_del")args=Some(Yh guestFn_htab_del,(ls,sh)) /\
Yl entry=Yl s /\ locals entry=ls /\
evaluate(Yh guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ Yl t=Yl last /\ (forall tab,Ya s(strlit "t")tab -> Ya entry(strlit "t")tab).
Lemma YceT {F} (s t:state 64 F):code s=Yi ->
evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\ exists rv,YfNK s t rv /\ (rv<>ValWord(n2w 1) -> t=set_clock(clock t)s).
Proof.
intros C E;destruct(YdH _ _ _ _ _ _ E)as(pos & u & _ & Tail & ->).
destruct(YdH _ _ _ _ _ _ Tail)as(leaf & z & _ & Call & ->).
lazymatch type of Call with evaluate(_,?q)=_=>set(arg_state:=q)in * end.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A in Call;try discriminate Call.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in Call;try discriminate Call.
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
assert(Code:code arg_state=Yi)by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(clock arg_state=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(?p,?st)]=>set(entry:=st)in *;destruct(evaluate(p,entry))as[[r|]last]eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct(negb _)in Call;try discriminate Call;injection Call as <-.
lazymatch goal with |- locals ?t=locals s /\ _=>set(finish:=t)end.
assert(Loc:locals finish=locals s).
{ unfold finish;apply YcED with(v:=pos);apply YcED with(v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn[extra.OPT_MMAP]in A.
assert(Ta:FLOOKUP(locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change(FLOOKUP(locals arg_state) (strlit "t"))with(eval arg_state(Var Local(strlit "t")))in Ta.
rewrite Ta in A;cbn[option.OPTION_BIND Basics.compose]in A.
lazymatch type of A with context[eval arg_state ?k]=>destruct(eval arg_state k)eqn:Key in A end;[|discriminate A].
cbn[option.OPTION_BIND Basics.compose]in A;injection A as <-;reflexivity.
- intro Miss;apply YaYU;[exact Loc|exact(Ya07 entry last v C B Miss)].
Qed.
Theorem YlDn {F} (s u t:state 64 F)r:
code s=Yi -> Qa5.Yal YLK s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) -> evaluate(YRj,s)=(r,t) -> r<>Some TimeOut ->
YfNK(dec_clock s)u(ValWord(n2w 1)).
Proof.
intros C Guard Body Run Good;destruct(YceT(dec_clock s)u C Body)as(_ & val & Site & Failed).
destruct(decide(val=ValWord(n2w 1)))as[->|Miss];[exact Site|].
specialize(Failed Miss);exfalso;apply Good.
unfold Qa5.Yal in Guard;destruct(eval s YLK)as[[[w]|fs|name fs]|]eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as[Take Clock];apply Bool.negb_true_iff in Clock.
assert(Next:evaluate(YRj,u)=(r,t)).
{ change(evaluate(While YLK truncate_body,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G,Take,Clock,fix_clock_evaluate,Body in Run;exact Run. }
assert(Sm:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Body)as B;cbn[dec_clock set_clock clock]in B;apply N.eqb_neq in Clock;lia. }
assert(U:u=set_clock(clock u)s)by(rewrite Failed at 1;destruct s;reflexivity).
apply(YbWf YRj s(clock u)r t Sm Run);rewrite <-U;exact Next.
Qed.
End QmM.

Module QMS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Definition YaGk:=site[nested;nested;nested;right_seq;nested;nested;right_seq;nested;nested]
(Yh guestFn_htab_del).
Definition Y0U:=match YaGk with Dec _ _ _(Seq shuffle _) =>shuffle|_=>panLang.Skip end.
Definition YafE:=match YaGk with Dec _ _ _(Seq _(Seq _ tail)) =>tail|_=>panLang.Skip end.
Definition YcMz:exp 64:=Op Sub[YeB 24;panLang.Const(n2w 1)].
Lemma YdoQ:YaGk=Dec(strlit "count")One YcMz
(Seq Y0U(Seq(panLang.Store(increment(strlit "t") (n2w 24)) (Var Local(strlit "count")))YafE)).
Proof. reflexivity. Qed.










Lemma Yf0i {F} (s t:state 64 F):Yl t=Yl s -> memory t=memory s.
Proof. intro H;exact(f_equal(@memory 64 F)H). Qed.
End QMS.

Module QNk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Definition Yahx := match YafE with Seq(If g _ _)_ => g | _=>panLang.Const(n2w 0)end.
Definition YbHd := match YafE with Seq _(Seq(panLang.Store a _)_) => a | _=>panLang.Const(n2w 0)end.
Definition YaaQ := match YafE with Seq(If _ _ no)_=>no|_=>panLang.Skip end.
Definition Ybxt := match YafE with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YeZv {F} (s t:state 64 F)tab leaf slot value :
Ya s(strlit "t")tab -> Ya s(strlit "leaf")leaf ->
eval s YbHd=Some(ValWord slot) ->
evaluate(Ybxt,s)=(Some(panSem.Return value),t) ->
forall x,x<>slot -> x<>(tab+n2w 72)%w -> memory t x=memory s x.
Proof.
intros T L A E x D H.
destruct(YcM _ _ _ _ _ _ E)as(u & Copy & Tail).
destruct(Ybi _ _ _ _ Copy)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf))by(cbn[eval];rewrite Lu;exact L).
destruct(YdXv _ _ _ _ _ _ _ _(Ybc u _ _(n2w 72)Tu)Le Tail)as(z & _ & _ & Other & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Z;subst t|discriminate End].
change(memory z x=memory s x);rewrite Other by exact H;eapply YbpH;[exact A|exact Copy|exact D].
Qed.
Theorem YgYD {F} (s t:state 64 F)tab leaf slot test value :
Ya s(strlit "t")tab -> Ya s(strlit "leaf")leaf ->
eval s YbHd=Some(ValWord slot) -> (tab+n2w 24)%w<>slot ->
eval s Yahx=Some(ValWord test) -> negb(bool_decide(test=n2w 0))=true ->
evaluate(YafE,s)=(Some(panSem.Return value),t) ->
Yj t tab 24=Yj s tab 24.
Proof.
intros T L A D G Yes E.
change(evaluate(Seq(If Yahx(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaaQ)Ybxt,s)=(Some(panSem.Return value),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(Yih(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybi _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Au:eval u YbHd=Some(ValWord slot))by(unfold YbHd in *;change(eval u(Op Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn[eval extra.OPT_MMAP]in *;rewrite Lu;exact A).
unfold Yj;rewrite(YeZv _ _ _ _ _ _ Tu Le Au E _ D)by frame_offsets.
destruct(YbE _ _ _ _ _ _(Ybc s _ _(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=_)Put)as(_ & _ & Other);apply Other;frame_offsets.
Qed.
End QNk.

Module Qea.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Definition YGC key off : exp 64 :=
Op Add[Var Local(strlit "nodes");Panop Mul[Var Local key;panLang.Const(n2w 32)];panLang.Const off].
Definition YbJ(nodes i off:word 64) := (nodes+(i*n2w 32+off))%w.
Lemma YBj {F} (s:state 64 F)key nodes i off :
Ya s(strlit "nodes")nodes -> Ya s key i ->
eval s(YGC key off)=Some(ValWord(YbJ nodes i off)).
Proof.
intros B I;unfold YGC;cbn[eval extra.OPT_MMAP];rewrite B,I.
change(Some(ValWord(nodes+(i*n2w 32+(off+n2w 0)))%w)=Some(ValWord(YbJ nodes i off)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YuJ(tab nodes:word 64)cap :=
w2n tab+88<=dimword 64 /\ w2n nodes+(cap+1)*32<=dimword 64 /\
(w2n tab+88<=w2n nodes \/ w2n nodes+(cap+1)*32<=w2n tab).
Lemma YqO nodes i off cap :
w2n(nodes:word 64)+(cap+1)*32<=dimword 64 -> w2n i<=cap -> w2n off<32 ->
w2n(YbJ nodes i off)=w2n nodes+w2n i*32+w2n off.
Proof.
intros Room I O;unfold YbJ,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 32:word 64))with 32.
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;apply N.add_assoc.
Qed.
Lemma YcMy tab nodes cap i off :
YuJ tab nodes cap -> w2n i<=cap -> w2n off<32 ->
(tab+n2w 24)%w<>YbJ nodes i off.
Proof.
intros(T & N & D)I O Eq;apply(f_equal w2n)in Eq;rewrite(YqO _ _ _ _ N I O)in Eq.
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 24:word 64))with 24 in Eq;change(dimword 64)with 18446744073709551616 in *;rewrite N.mod_small in Eq by lia;lia.
Qed.
End Qea.

Module QFl.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq Qdt.
Local Opaque Yi guestAst.



Import Qbar QQ Qaqf QaY.
Import QaZw QG.
Import SourceSemantics.
Import HostMemory.
Import QTQ.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst YoD Y6M.

Import QfX.
Import Qay Qa5 Qxv.

Import Qbbx Qaj.

Import Parameters.
Import Q2H Qiz Qb3 Qdn.
Import pan_globalsProof.
Definition YeGn {F} key(s:state 64 F)r t:= clock t=clock s /\
(YmW r=true -> exists addr,memaddrs s addr /\ t=set_var key(panSem.Val(memory s addr))s).
Lemma Yjv5 {F} key a(s t:state 64 F)r :
evaluate(Assign Local key(panLang.Load One a),s)=(r,t) -> YeGn key s r t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval].
destruct(eval s a)as[[[addr]|fs|nm fs]|];try solve[intros[= <- <-];split;[reflexivity|discriminate]].
cbn[ValWord mem_load mem_load_f];destruct(is_wf_shape _ _)in *;try solve[intros[= <- <-];split;[reflexivity|discriminate]].
destruct(classical_dec _)as[D|];try solve[intros[= <- <-];split;[reflexivity|discriminate]].
destruct(is_valid_value _ _ _ _);intros[= <- <-];split;try reflexivity;try discriminate;intros _;exists addr;auto.
Qed.
Lemma Ygki {F} key g l h(s t:state 64 F)r :
evaluate(If g(Assign Local key(panLang.Load One l)) (Assign Local key(panLang.Load One h)),s)=(r,t) ->
YeGn key s r t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|fs|nm fs]|];try solve[intros[= <- <-];split;[reflexivity|discriminate]].
destruct(negb _);apply Yjv5.
Qed.
Lemma Yghj {F} (s : state 64 F)r t : evaluate(leaf_body,s)=(r,t) ->
YeGn(strlit "n")s r t.
Proof.
unfold leaf_body,Yh,guestFn_htab_find_leaf;cbn[panLang.body].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with |- context[match eval s ?e with _ => _ end] => destruct(eval s e)as[v|]end;
[|intros E;injection E as <- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as <- <-;split; [reflexivity|discriminate]].
match goal with |- context[evaluate(Seq ?first ?second,?st)] =>
set(inner := st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as <- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>
rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;
destruct(eval inner g)as[[[w]|xs|nm xs]|]end;
try solve[injection S as <- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as <- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
apply Ygki in S. destruct S as[C U];split; [exact C|]. intro repeat.
destruct(U repeat)as(addr & D & ->). exists addr;split;[exact D|apply YbOn;discriminate].
Qed.


Lemma Yjv4 {F} (s:state 64 F)r t : evaluate(Yzz,s)=(r,t) ->
clock s<=1+clock t \/ exists addr,memaddrs s addr /\ 0<clock s /\
evaluate(Yzz,set_var(strlit "n") (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yzz evaluate_body]in E.
destruct(eval s(YAG(strlit "n")))as[[[w]|fs|nm fs]|]eqn:G;try(injection E as <- <-;left;lia).
destruct(negb _)in E;[|injection E as <- <-;left;lia].
destruct(clock s=?0)eqn:C in E;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:B in E.
destruct(Yghj _ _ _ B)as(Cl & Next);cbn[clock dec_clock set_clock]in Cl.
destruct(YmW res)eqn:Again.
- destruct(Next eq_refl)as(addr & Dom & ->);right;exists addr;split;[exact Dom|split;[lia|]].
destruct res as[res|];[destruct res|];try discriminate Again;exact E.
- destruct res as[res|];[destruct res|];try discriminate Again;injection E as <- <-;left;lia.
Qed.
Definition YAg:N:=3888119741.
Definition Ybg7 i:word 64:=(n2w sourceBase+n2w i*n2w 8)%w.
Lemma Ycsd addr:ordinaryDomain addr -> exists i,i<YAg /\ addr=Ybg7 i.
Proof. unfold ordinaryDomain;intro D;apply pan_globalsProof.in_addresses in D as(i & Eq & Bound);exists i;split;assumption. Qed.
Definition Ycq0 {F} (s:state 64 F)i:=if i=?0 then s else
set_var(strlit "n") (panSem.Val(memory s(Ybg7(i-1))))s.
Theorem YjBS {F}:@Ysi F Yzz(2+YAg).
Proof.
intros s r t M Run Good.
assert(Advance:forall i k o u,i<1+YAg -> evaluate(Yzz,set_clock k(Ycq0 s i))=(o,u) ->
o<>Some TimeOut -> k<=1+clock u \/ exists j,j<1+YAg /\ 0<k /\ evaluate(Yzz,set_clock(k-1) (Ycq0 s j))=(o,u)).
{ intros i k o u _ E _;destruct(Yjv4 _ _ _ E)as[Stop|(addr & In & Pos & Next)];[left;exact Stop|].
assert(D:ordinaryDomain addr).
{ change(memaddrs(Ycq0 s i)addr)in In;unfold Ycq0 in In;destruct(i=?0);change(memaddrs s addr)in In;rewrite(proj2 M)in In;exact In. }
destruct(Ycsd _ D)as(j & Small & ->);right;exists(1+j);split;[lia|split;[exact Pos|]].
unfold Ycq0 in *;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;destruct(i=?0);[exact Next|].
unfold set_var in Next;cbn[dec_clock set_clock clock set_locals locals memory]in Next;rewrite FUPDATE_EQ in Next;exact Next. }
eapply(Yb07 Yzz(Ycq0 s) (1+YAg)Advance(clock s)0);[unfold YAg;lia| |exact Good].
change(evaluate(Yzz,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.
Theorem YcXt {F}:@Ysi F(Yh guestFn_htab_find_leaf) (2+YAg).
Proof.
apply Yapv,Yapv,Yapv;replace(2+YAg)with((2+YAg)+0)by lia.
apply YayZ;[apply YjBS|]. apply Y9q,Ycsc,Ybe4;reflexivity.
Qed.
Import Qb6 Qgn.
Definition leaf_price:=YaHp(Yh guestFn_htab_find_leaf) (2+YAg).
Definition leaf_lookup f:=if bool_decide(f=strlit "htab_find_leaf")then leaf_price else Yd2R f.
Lemma Yghx {F}:@Ydk F leaf_lookup.
Proof.
intros f args p sh n D Q;unfold leaf_lookup in Q;destruct(bool_decide _)eqn:Leaf.
- apply bool_decide_spec in Leaf;subst f.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact(Ya4y _ _ _ Q YcXt).
- exact(Yhkk _ _ _ _ _ D Q).
Qed.
Definition Yeny:=YdL leaf_lookup(Yh guestFn_htab_del).
Definition Yenw f:=if bool_decide(f=strlit "htab_del")then Yeny else leaf_lookup f.
Lemma YfNN {F}:@Ydk F Yenw.
Proof.
intros f args p sh n D Q;unfold Yenw in Q;destruct(bool_decide _)eqn:Del.
- apply bool_decide_spec in Del;subst f.
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact(Ye7 _ Yghx _ _ Q).
- exact(Yghx _ _ _ _ _ D Q).
Qed.
Definition Yip2:=YdL Yenw truncate_body.
Example checked_access_prices :
(leaf_price,Yeny,Yip2)=(Some 167189148973,Some 5268402250293,Some 5268402250320).
Proof. vm_compute;reflexivity. Qed.
Theorem YfNO {F}:@Ycm F YI truncate_body 5268402250320.
Proof. exact(Ye7 _ YfNN _ _(f_equal snd checked_access_prices)). Qed.
End QFl.

Module Qbd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Definition Yc5q:=match YaaQ with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition Ydm9:=match YaaQ with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition Yfa {F} (s:state 64 F)nodes i off w :=
memory s(YbJ nodes i(n2w off))=panSem.Word w.
Lemma Yb2V {F} (s:state 64 F)key nodes i off w v :
Ya s(strlit "nodes")nodes -> Ya s key i -> Yfa s nodes i off w ->
eval s(panLang.Load One(YGC key(n2w off)))=Some v -> v=ValWord w.
Proof.
intros B I M E;cbn[eval]in E;rewrite(YBj _ _ _ _ _ B I)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;[unfold Yfa in M;rewrite M in E;now injection E|discriminate E].
Qed.
Lemma YaS {F} (s:state 64 F)k w:Ya(set_var k(ValWord w)s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma Yav {F} (s:state 64 F)k v j w:k<>j -> Ya s j w -> Ya(set_var k v s)j w.
Proof. intros D H;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. Qed.
Definition YaRN {F} (s:state 64 F)p g left :=
set_var(strlit "s") (ValWord left) (set_var(strlit "g") (ValWord g) (set_var(strlit "p") (ValWord p)s)).
Lemma YgSv {F} (s t:state 64 F)nodes leaf p g left :
Ya s(strlit "nodes")nodes -> Ya s(strlit "leaf")leaf ->
Yfa s nodes leaf 0 p -> Yfa s nodes p 0 g -> Yfa s nodes p 8 left ->
evaluate(YaaQ,s)=(None,t) ->
exists u,evaluate(Seq Ydm9 Yc5q,YaRN s p g left)=(None,u) /\ memory u=memory t.
Proof.
intros B L P G S E;destruct(YdH _ _ _ _ _ _ E)as(vp & a & Vp & Ea & ->).
pose proof(Yb2V _ _ _ _ _ _ _ B L P Vp)as ->.
set(one:=set_var(strlit "p") (ValWord p)s)in *.
assert(B1:Ya one(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B]).
assert(P1:Ya one(strlit "p")p)by apply YaS.
destruct(YdH _ _ _ _ _ _ Ea)as(vg & b & Vg & Eb & ->).
pose proof(Yb2V one _ _ _ 0 g _ B1 P1 G Vg)as ->.
set(two:=set_var(strlit "g") (ValWord g)one)in *.
assert(B2:Ya two(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B1]).
assert(P2:Ya two(strlit "p")p)by(apply Yav;[discriminate|exact P1]).
destruct(YdH _ _ _ _ _ _ Eb)as(vl & c & Vl & Ec & ->).
pose proof(Yb2V two _ _ _ 8 left _ B2 P2 S Vl)as ->.
exists c;split;[exact Ec|reflexivity].
Qed.
Theorem Yg65 {F} (s t:state 64 F)nodes p leaf left right :
Ya s(strlit "nodes")nodes -> Ya s(strlit "p")p ->
Ya s(strlit "leaf")leaf -> Ya s(strlit "s")left ->
Yfa s nodes p 16 right -> evaluate(Ydm9,s)=(None,t) ->
t=if bool_decide(left=leaf)then set_var(strlit "s") (ValWord right)s else s.
Proof.
intros B P L S M E.
change(evaluate(If(Cmp Equal(Var Local(strlit "s")) (Var Local(strlit "leaf")))
(Assign Local(strlit "s") (panLang.Load One(YGC(strlit "p") (n2w 16))))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite S,L in E.
cbn[ValWord word_cmp]in E;destruct(bool_decide(left=leaf))eqn:D.
- change(evaluate(Assign Local(strlit "s") (panLang.Load One(YGC(strlit "p") (n2w 16))),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(panLang.Load One(YGC(strlit "p") (n2w 16))))as[v|]eqn:R;try discriminate E.
pose proof(Yb2V _ _ _ _ _ _ _ B P M R)as ->.
destruct(is_valid_value _ _ _ _)in E;[now injection E|discriminate E].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;now injection E.
Qed.
End Qbd.

Module QgP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Lemma Ybz5 {F} key a(s t:state 64 F)v r :
eval s(panLang.Load One a)=Some(ValWord v) ->
evaluate(Assign Local key(panLang.Load One a),s)=(r,t) -> YmW r=true -> t=set_var key(ValWord v)s.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite R in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[reflexivity|discriminate].
Qed.
Lemma Yar9 {F} (s:state 64 F)nodes i off key w :
Ya s(strlit "nodes")nodes -> Ya s key i -> Yfa s nodes i off w ->
memaddrs s(YbJ nodes i(n2w off)) ->
eval s(panLang.Load One(YGC key(n2w off)))=Some(ValWord w).
Proof.
intros B I V D;cbn[eval];rewrite(YBj _ _ _ _ _ B I).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold Yfa in V;rewrite V;reflexivity|contradiction].
Qed.
Definition Ykm {F} (s:state 64 F)nodes i off w:=
Yfa s nodes i off w /\ memaddrs s(YbJ nodes i(n2w off)).
Lemma Ya5P {F} (s t:state 64 F)nodes i bits b l h r :
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")i -> Ya s(strlit "keybits")bits ->
Ykm s nodes i 24 b -> (b<>bits -> Ykm s nodes i 8 l /\ Ykm s nodes i 16 h) ->
evaluate(leaf_body,s)=(r,t) -> YmW r=true ->
b<>bits /\ (t=set_var(strlit "n") (ValWord l)s \/ t=set_var(strlit "n") (ValWord h)s).
Proof.
intros B I Bits(Val & Dom)Links E Repeats.
pose proof(Yar9 s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as <- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in *.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yav;[discriminate|exact Bits]).
change(set_locals(locals s |+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as <- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|];destruct(Links Diff)as[(Vl & Dl) (Vh & Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yav;[discriminate|exact I]).
destruct(eval u _)as[[[v]|xs|nm xs]|]in Body;try(injection Body as <- <-;discriminate Repeats).
destruct(negb _)in Body.
+ left;pose proof(Ybz5 _ _ u z _ r(Yar9 u nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply YbOn;discriminate.
+ right;pose proof(Ybz5 _ _ u z _ r(Yar9 u nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply YbOn;discriminate.
Qed.
Import QaH QmE Qb6 QhQ QQ.
Definition Yjq8 := YdL YvA leaf_body.
Lemma YhZ0 : Yjq8=Some 39. Proof. vm_compute;reflexivity. Qed.
Definition Yqv {F} (s:state 64 F)nodes bits(live:word 64->Prop) (tag:word 64->word 64) :=
forall i,live i -> Ykm s nodes i 24(tag i) /\ w2n(tag i)<=w2n bits /\
(tag i<>bits -> exists l h,Ykm s nodes i 8 l /\ Ykm s nodes i 16 h /\
live l /\ live h /\ w2n(tag i)<w2n(tag l) /\ w2n(tag i)<w2n(tag h)).
Definition YaFI(bits tag:word 64):=1+(w2n bits-w2n tag).
Lemma YjTT {F} (s t:state 64 F)nodes bits live tag i r k :
mapped s -> Yqv s nodes bits live tag -> live i ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "keybits")bits -> Ya s(strlit "n")i ->
evaluate(Yzz,s)=(r,t) -> r<>Some TimeOut -> source_work YI Yzz s=Some k ->
k<=4+43*YaFI bits(tag i).
Proof.
intros M Order Live B K I Run Good Work.
set(inv:=fun(st:state 64 F)j=>mapped st /\ Yqv st nodes bits live tag /\
Ya st(strlit "nodes")nodes /\ Ya st(strlit "keybits")bits /\
exists x,live x /\ Ya st(strlit "n")x /\ j=YaFI bits(tag x)).
eapply(YnI YI(YAG(strlit "n"))leaf_body inv 39);
[|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact K|exists i;auto]]]]|exact Run|exact Good|exact Work].
intros st j v res u(Map & O & Nodes & Bits & x & Valid & X & ->)_ _ _ Body Nt;split.
- intros h H;exact(Ye7 _ Yy7 _ _ YhZ0(dec_clock st)res u h Map Body Nt H).
- assert(Next:YmW res=true -> exists m,m<YaFI bits(tag x) /\ inv u m).
{ intro Repeat;destruct(O _ Valid)as(Tag & Le & Edges).
destruct(decide(tag x=bits))as[Eq|Diff].
- destruct(Ya5P(dec_clock st)u nodes x bits(tag x)x x res Nodes X Bits Tag ltac:(contradiction)Body Repeat)as(Ne & _);contradiction.
- destruct(Edges Diff)as(l & h & L & H & VL & VH & LtL & LtH).
destruct(Ya5P(dec_clock st)u nodes x bits(tag x)l h res Nodes X Bits Tag ltac:(auto)Body Repeat)as(_ & [->| ->]).
all: lazymatch goal with |- context[set_var _(ValWord ?child)_]=>exists(YaFI bits(tag child));split;
[destruct(O child ltac:(assumption))as(_ & bound & _);unfold YaFI;lia|
unfold inv;split;[exact Map|split;[exact O|split;[apply Yav;[discriminate|exact Nodes]|split;[apply Yav;[discriminate|exact Bits]|exists child;split;[assumption|split;[apply YaS|reflexivity]]]]]]]end. }
destruct res as[res|];[destruct res|];try(apply Next;reflexivity);unfold YaFI;lia.
Qed.
Definition Ycq2 width:=4+43*(1+width).
Corollary YjrZ {F} (s t:state 64 F)nodes bits live tag i r k width :
mapped s -> Yqv s nodes bits live tag -> live i ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "keybits")bits -> Ya s(strlit "n")i ->
w2n bits<=width -> evaluate(Yzz,s)=(r,t) -> r<>Some TimeOut -> source_work YI Yzz s=Some k ->
k<=Ycq2 width.
Proof.
intros M O V B K I Cap E Good W;pose proof(YjTT _ _ _ _ _ _ _ _ _ M O V B K I E Good W);
unfold YaFI,Ycq2 in *;lia.
Qed.
End QgP.

Module QmG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Import QgP QQ QaH QdG Qrp Qdx Qu6.
Definition YaDs:exp 64:=Panop Mul[YeB 0;panLang.Const(n2w 8)].
Definition Ya51(root:word 64)width:=if bool_decide(root=n2w 0)then 4 else Ycq2 width.
Definition YMl(root:word 64)width:=7+(5+(5+(1+(Ya51 root width+2)))).
Lemma Ydn {F} (s:state 64 F)tab off w:
Ya s(strlit "t")tab -> memaddrs s(tab+n2w off)%w -> Yj s tab off=panSem.Word w ->
eval s(YeB off)=Some(ValWord w).
Proof.
intros T D Cell;unfold YeB;cbn[eval];rewrite(Ybc _ _ _ _ T).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold Yj in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma YjyK {F} (s:state 64 F)nodes bits live tag root width:
mapped s -> (root<>n2w 0 -> Yqv s nodes bits live tag /\ live root) ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "keybits")bits -> Ya s(strlit "n")root ->
w2n bits<=width -> Qdx.YbV s Yzz(Ya51 root width).
Proof.
intros M Tree N B Root Cap;unfold Ya51;destruct(bool_decide(root=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst root;intros r t k E Good Work.
rewrite Ybn in Work;cbn[Yzz work_layer]in Work.
unfold Yal,YAG in Work;cbn[eval]in Work;rewrite Root in Work.
change(Some 4=Some k)in Work;now injection Work as <-.
- assert(Diff:root<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Tree Diff)as[O L];intros r t k E Good Work.
exact(YjrZ s t nodes bits live tag root r k width M O L N B Root Cap E Good Work).
Qed.
Theorem YcW8 {F} (s:state 64 F)tab bytes nodes root live tag width :
mapped s -> Ya s(strlit "t")tab ->
(forall off w,(off,w)=(0,bytes) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) ->
(root<>n2w 0 -> Yqv s nodes(bytes*n2w 8)%w live tag /\ live root) ->
w2n bytes*8<=width -> Qdx.YbV s(Yh guestFn_htab_find_leaf) (YMl root width).
Proof.
intros M T Header Tree Width r t k Run Good Work.
destruct(Header 0 bytes ltac:(auto))as[D0 H0].
destruct(Header 40 nodes ltac:(auto))as[D40 H40].
destruct(Header 56 root ltac:(auto))as[D56 H56].
unfold YMl.
eapply(Yqr(strlit "keybits")One YaDs _ s t r k _);[|exact Run|exact Good|exact Work].
intros bits Vbits u o h U Ok H;unfold YaDs in Vbits;cbn[eval extra.OPT_MMAP]in Vbits;rewrite(Ydn _ _ _ _ T D0 H0)in Vbits.
change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Vbits;injection Vbits as <-.
set(s1:=set_var(strlit "keybits") (ValWord(bytes*n2w 8)%w)s)in *.
assert(T1:Ya s1(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
eapply(Yqr(strlit "nodes")One(YeB 40)_ s1 u o h _);[|exact U|exact Ok|exact H].
intros nv Vn a b j A G J;rewrite(Ydn s1 tab 40 nodes T1 D40 H40)in Vn;injection Vn as <-.
set(s2:=set_var(strlit "nodes") (ValWord nodes)s1)in *.
assert(T2:Ya s2(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
eapply(Yqr(strlit "n")One(YeB 56)_ s2 a b j _);[|exact A|exact G|exact J].
intros rv Vr c d z C Nt Z;rewrite(Ydn s2 tab 56 root T2 D56 H56)in Vr;injection Vr as <-.
set(entry:=set_var(strlit "n") (ValWord root)s2)in *.
refine((Ys3 entry Yzz(panLang.Return(Var Local(strlit "n"))) (Ya51 root width)2 _ _)d c z C Nt Z).
- apply(YjyK entry nodes(bytes*n2w 8)%w live tag root width);[exact M|exact Tree| | |apply YaS|].
+ apply Yav;[discriminate|apply YaS].
+ apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]].
+ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8.
eapply N.le_trans;[apply N.Div0.mod_le;discriminate|exact Width].
- intros mid _ res endst total _ _ W;rewrite Ybn in W;injection W as <-;reflexivity.
Qed.
End QmG.

Module Qd0.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Definition YbgC : prog 64:=match Yh guestFn_htab_new_leaf with
| DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Dec _ _ _(Seq _ q))))))))=>q
| _=>panLang.Skip end.
Definition Ybtx:exp 64:=Panop Mul[Var Local(strlit "klen");Const(n2w 8)].
Definition YdIS:exp 64:=Op Add[YeB 48;Panop Mul[Var Local(strlit "pos");Const(n2w 8)]].
Definition Ye8(order pos:word 64):=(order+pos*n2w 8)%w.
Lemma YcV0:YbgC=Seq(panLang.Store(YGC(strlit "n") (n2w 24))Ybtx)
(Seq(panLang.Store YdIS(Var Local(strlit "n"))) (Seq(panLang.Store(increment(strlit "t") (n2w 24))
(increment(strlit "pos") (n2w 1))) (panLang.Return(Var Local(strlit "n"))))).
Proof. reflexivity. Qed.
Lemma YdIT {F} (s:state 64 F)order pos:
eval s(YeB 48)=Some(ValWord order) -> Ya s(strlit "pos")pos ->
eval s YdIS=Some(ValWord(Ye8 order pos)).
Proof.
intros O P;unfold YdIS;cbn[eval extra.OPT_MMAP];rewrite O,P.
change(Some(ValWord(order+((pos*n2w 8)+n2w 0))%w)=Some(ValWord(Ye8 order pos)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Yghz {F} (s t:state 64 F)tab nodes idx bytes pos order ret :
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes -> Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w -> Yj s tab 48=panSem.Word order ->
let tag:=YbJ nodes idx(n2w 24)in let ordinal:=Ye8 order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ Ykm t nodes idx 24(bytes*n2w 8)%w /\
memory t ordinal=panSem.Word idx /\ Yj t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YcV0 in E.
destruct(YcM _ _ _ _ _ _ E)as(u & Mark & Tail).
assert(Bits:eval s Ybtx=Some(ValWord(bytes*n2w 8)%w))by(cbn[Ybtx eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbE _ _ _ _ _ _(YBj s _ _ _(n2w 24)B I)Bits Mark)as(Mapped & Tag & Other).
destruct(Ybi _ _ _ _ Mark)as(Lu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(YeB 48)=Some(ValWord order)).
{ apply(Ydn _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Index & Tail2).
destruct(YbE _ _ _(Var Local(strlit "n"))_ _(YdIT _ _ _ Ord Pu)Iu Index)as(_ & At & NotAt).
destruct(Ybi _ _ _ _ Index)as(Lv & _).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcM _ _ _ _ _ _ Tail2)as(z & Count & End).
destruct(YbE _ _ _ _ _ _(Ybc v _ _(n2w 24)Tv) (Ybc v _ _(n2w 1)Pv)Count)as(_ & New & NotCount).
destruct(Ybi _ _ _ _ Count)as(Lz & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;[split|split]].
- unfold Yfa;change(memory z tag=panSem.Word(bytes*n2w 8)%w);rewrite NotCount,NotAt by assumption;exact Tag.
- change(memaddrs z tag);rewrite(proj1(evaluate_invariants _ _ _ _ Count)),(proj1(evaluate_invariants _ _ _ _ Index)),Du;exact Mapped.
- change(memory z ordinal=panSem.Word idx);rewrite NotCount by exact Sep3;exact At.
- exact New.
Qed.
Import QmM QaX Qat Qap QaP.


Definition Ybwx:=Seq(panLang.Store(increment(strlit "t") (n2w 56)) (Var Local(strlit "nl"))) (panLang.Return(Const(n2w 0))).
Lemma Ykkr {F} (s t:state 64 F)tab nodes idx bits ret :
Ya s(strlit "t")tab -> Ya s(strlit "nl")idx -> Ykm s nodes idx 24 bits ->
YbJ nodes idx(n2w 24)<>(tab+n2w 56)%w ->
evaluate(Ybwx,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\ Yj t tab 56=panSem.Word idx /\
Yqv t nodes bits(fun i=>i=idx) (fun _=>bits).
Proof.
intros T I(Tag & Dom)Diff E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nl"))_ _(Ybc _ _ _(n2w 56)T)I Put)as(_ & Root & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;[exact Root|]];intros i ->;split;[split|split].
- unfold Yfa;change(memory u(YbJ nodes idx(n2w 24))=panSem.Word bits);rewrite Other by exact Diff;exact Tag.
- change(memaddrs u(YbJ nodes idx(n2w 24)));rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Dom.
- reflexivity.
- contradiction.
Qed.
Import QN.
Definition YrW:=match Yh guestFn_htab_set with
| Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ arm _)_))))=>arm|_=>panLang.Skip end.
End Qd0.

Module QgV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qat QaX QaC Qak QaJ Qa7 QcE QY.
Open Scope N_scope.
Local Opaque evaluate.
Definition hfield off:=increment(strlit "t") (n2w off).
Definition write_field off(e:exp 64):=panLang.Store(hfield off)e.
Definition YdTE cap:YavD:=[(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,cap)].
Definition YdTy:=Seq(write_field 56(Const(n2w 0))) (Seq(write_field 64(Const(n2w 1)))
(Seq(write_field 72(Const(n2w 0))) (Seq(write_field 80(Var Local(strlit "ncap"))) (panLang.Return(Var Local(strlit "t")))))).
Definition YeM0:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Const(n2w 8)].
Definition Ygf7 f:=DecCall(strlit "order")One f[YeM0]
(Seq(write_field 48(Var Local(strlit "order")))YdTy).
Lemma YgYv {F} (s:state 64 F)tab cap:Ya s(strlit "t")tab -> Ya s(strlit "ncap")cap ->
store_trace s tab(ValWord tab) (YdTE cap)YdTy.
Proof.
unfold Ya;intros T C;cbv[YdTy YdTE write_field store_trace hfield increment];
repeat(split;[trace_field|]);trace_field.
Qed.
Lemma Ylor {F} (s t:state 64 F)off v:evaluate(write_field off v,s)=(None,t) -> exists tab,Ya s(strlit "t")tab.
Proof.
unfold write_field,hfield;rewrite evaluate_eqn;cbn[evaluate_body increment eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s) (strlit "t"))as[[[tab]|xs|nm xs]|]eqn:T;try discriminate;intro;exists tab;exact T.
Qed.
Lemma YjTf {F} (s:state 64 F)vs:extra.OPT_MMAP(eval s) [YeM0]=Some vs ->
exists cap,Ya s(strlit "ncap")cap.
Proof.
cbn[extra.OPT_MMAP YeM0 eval];destruct(FLOOKUP(locals s) (strlit "ncap"))as[[[cap]|xs|nm xs]|]eqn:C;try discriminate;intro;exists cap;exact C.
Qed.
Definition YjdS {F} (t:state 64 F)ret:=exists tab cap,ret=ValWord tab /\
Yj t tab 56=panSem.Word(n2w 0) /\ Yj t tab 64=panSem.Word(n2w 1) /\
Yj t tab 72=panSem.Word(n2w 0) /\ Yj t tab 80=panSem.Word cap.
Definition YbVa {F} p:=forall(s t:state 64 F)ret,evaluate(p,s)=(Some(panSem.Return ret),t) -> YjdS t ret.
Lemma Yjn1 {F} f:@YbVa F(Ygf7 f).
Proof.
intros s t ret E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & val & z & last & Args & _ & _ & Run & ->).
destruct(YjTf _ _ Args)as(cap & C).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(Ylor _ _ 48 _ Put)as(tab & T).
destruct(Ybi _ _ _ _ Put)as(Loc & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Loc;exact T).
assert(Cu:Ya u(strlit "ncap")cap)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(Yah4 u u last _ _ _ _ ret eq_refl(YgYv _ _ _ Tu Cu)Tail)as(-> & _ & M).
exists tab,cap;split;[reflexivity|];unfold Yj;change(memory(YcP s last(strlit "order")))with(memory last).
repeat split; (rewrite M,YSp;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
Lemma YhRB {F} k sh e q : @YbVa F q -> @YbVa F(Dec k sh e q).
Proof.
intros H s t v E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & z & _ & R & ->);exact(H _ _ _ R).
Qed.
Lemma YhRA {F} k sh f es q : @YbVa F q -> @YbVa F(DecCall k sh f es q).
Proof.
intros H s t v E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & _ & _ & _ & R & ->);exact(H _ _ _ R).
Qed.
Lemma YhRC {F} p q:falls_through p=true -> @YbVa F q -> @YbVa F(Seq p q).
Proof.
intros Fall H s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:L in E;[injection E as -> ->;exact(False_ind _(Yih p Fall _ _ _ L))|exact(H _ _ _ E)].
Qed.
Ltac check_constructor_root :=
repeat first[apply Yjn1 |apply YhRA|apply YhRB|apply YhRC;[reflexivity|]].
End QgV.

Module Qk9.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import QgV.
Import QaX.
Definition YG8:exp 64:=Cmp NotEqual(Var Local(strlit "f")) (Const(n2w 0)).
Definition Yza:exp 64:=Cmp Lower(YeB 80) (Var Local(strlit "next")).
Lemma YabB {F} (s t:state 64 F)e yes q r :
eval s e=Some(ValWord(n2w 0)) -> evaluate(Seq(If e yes panLang.Skip)q,s)=(r,t) -> evaluate(q,s)=(r,t).
Proof.
intro V;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite V.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;rewrite(evaluate_eqn panLang.Skip);exact(fun E=>E).
Qed.
Import Qay QaH.
Lemma Yfj2 {F} (s:state 64 F)k e p w :
eval s e=Some(ValWord w) -> block_run YI(Dec k One e p)s=
Ylp(1+operand_steps e) (block_run YI p(set_var k(ValWord w)s)).
Proof. intro V;cbn[block_run];rewrite V.
assert(B:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite B;reflexivity. Qed.
Lemma Yg7R {F} (s:state 64 F)e yes q :
eval s e=Some(ValWord(n2w 0)) -> block_run YI(Seq(If e yes panLang.Skip)q)s=
Ylp 1(Yto(Some(2+operand_steps e)) (block_run YI q s)).
Proof.
intro V;cbn[block_run];rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite V.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;rewrite(evaluate_eqn panLang.Skip).
cbn[ValWord evaluate_body YI Ylp option_map].
assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity);rewrite Z;cbn[negb Ylp option_map].
change(Ylp 1(Yto(Some((1+operand_steps e)+1)) (block_run YI q s))=Ylp 1(Yto(Some(2+operand_steps e)) (block_run YI q s))).
replace(1+operand_steps e+1)with(2+operand_steps e)by lia;reflexivity.
Qed.
Theorem YhAZ {F} (s t:state 64 F)tab next cap ret :
Ya s(strlit "t")tab ->
(forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) ->
w2n next<=w2n cap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ Yj t tab 64=panSem.Word(next+n2w 1)%w /\
(forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a) /\
source_work YI(Yh guestFn_htab_new_node)s=Some 40.
Proof.
intros T Fields Bound Run.
destruct(Fields _ _(or_introl eq_refl))as(Df & Mf).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn & Mn).
destruct(Fields _ _(or_intror(or_intror eq_refl)))as(Dc & Mc).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
change(eval s(YeB 72)=Some f)in Read.
rewrite(Ydn s tab 72 _ T Df Mf)in Read;injection Read as <-.
set(u:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(Tu:Ya u(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Fz:eval u YG8=Some(ValWord(n2w 0))).
{ cbn[YG8 eval];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply(YabB _ _ _ _ _ _ Fz)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last2 & Read & Tail & ->).
change(eval u(YeB 64)=Some v)in Read.
rewrite(Ydn u tab 64 next Tu Dn Mn)in Read;injection Read as <-.
set(v:=set_var(strlit "next") (ValWord next)u)in *.
assert(Tv:Ya v(strlit "t")tab)by(apply Yav;[discriminate|exact Tu]).
assert(NoGrow:eval v Yza=Some(ValWord(n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn v tab 80 cap Tv Dc Mc);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "next"=strlit "next"))as[_|Bad];[|contradiction];cbn[ValWord word_cmp]. rewrite word_lo_w2n;destruct(N.ltb_spec(w2n cap) (w2n next));[lia|reflexivity]. }
apply(YabB _ _ _ _ _ _ NoGrow)in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & finish & Read & Writes & ->).
change(eval v(YeB 64)=Some n)in Read.
rewrite(Ydn v tab 64 next Tv Dn Mn)in Read;injection Read as <-.
set(w:=set_var(strlit "n") (ValWord next)v)in *.
assert(Tw:Ya w(strlit "t")tab)by(apply Yav;[discriminate|exact Tv]).
pose proof(YaS v(strlit "n")next)as Nw.
destruct(YcM _ _ _ _ _ _ Writes)as(z & Put & End).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 64)Tw) (Ybc w _ _(n2w 1)Nw)Put)as(_ & Slot & Outside).
destruct(Ybi _ _ _ _ Put)as(L & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;change(Ya w(strlit "n")next)in Nw;rewrite L,Nw in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
repeat split;try assumption;try reflexivity.
apply Ye9r;cbn[Yh guestFn_htab_new_node body].
erewrite Yfj2 by exact(Ydn _ _ _ _ T Df Mf);fold u.
erewrite Yg7R by exact Fz.
erewrite Yfj2 by exact(Ydn _ _ _ _ Tu Dn Mn);fold v.
erewrite Yg7R by exact NoGrow.
erewrite Yfj2 by exact(Ydn _ _ _ _ Tv Dn Mn);fold w.
cbn[block_run];rewrite Put;reflexivity.
Qed.
Theorem YaiE {F} (s t:state 64 F)tab next cap ret :
Ya s(strlit "t")tab ->
(forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w) ->
w2n next<=w2n cap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ Yj t tab 64=panSem.Word(next+n2w 1)%w /\
(forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a).
Proof. intros T H B E;destruct(YhAZ _ _ _ _ _ _ T H B E)as(R & S & M & _);auto. Qed.
End Qk9.

Module QfZ.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Definition copy_call dst src len:prog 64:=Call(Some(None,None)) (strlit "memcpy") [dst;src;len].
Lemma copy_call_range {F} (s t:state 64 F)dst src len base size:
code s=Yi -> eval s dst=Some(ValWord base) -> eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 -> w2n base+size<=dimword 64 ->
evaluate(copy_call dst src len,s)=(None,t) ->
locals t=locals s /\ YdA s t(w2n base)size.
Proof.
intros C D Len Fit Room E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite D,Len in E;destruct(eval s src)as[v|];try discriminate E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup)in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memcpy,entry))as[[r|]u]eqn:R;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
split;[reflexivity|exact(YVH entry u base size _ ltac:(reflexivity)ltac:(reflexivity)Fit Room R)].
Qed.
Lemma Ycjk {F} (s:state 64 F)dst src len size :
code s=Yi -> eval s len=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
Qdx.YbV s(copy_call dst src len) (YI(copy_call dst src len)+(38+96*(size/8+size mod 8))).
Proof.
intros C Len Fit;apply YaGI;intros vs p ls sh A L;cbn[extra.OPT_MMAP]in A;rewrite Len in A.
destruct(eval s dst),(eval s src);try discriminate A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
intros r t k _ _ W;eapply YeIS in W;[exact W|exact Fit|reflexivity].
Qed.
Definition YXU:exp 64:=Op Add[YeB 32;Panop Mul[Var Local(strlit "n");Var Local(strlit "stride")]].
Definition Y5R:=copy_call YXU(Var Local(strlit "key")) (Var Local(strlit "klen")).


Theorem YbJe {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size :
code s=Yi -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w -> Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) -> Ya s(strlit "stride") (n2w stride) -> Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(Y5R,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> Yj t tab off=Yj s tab off) /\
(forall a,w2n nodes<=w2n a -> memory t a=memory s a) /\
Qdx.YbV s Y5R(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YXU=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;right;rewrite Address;lia.
- pose proof(Ycjk s YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
End QfZ.

Module QuL.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QdG Qb6 QmE QAi Qrp Qat Qk9 QQ QfZ QaC.
Definition Ya5O:=match Yh guestFn_htab_new_leaf with
| DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q | _=>panLang.Skip end.
Definition YZH:=Dec(strlit "klen")One(YeB 0)
(Dec(strlit "stride")One(YeB 8) (Seq Y5R Ya5O)).
Lemma Y3K:Yh guestFn_htab_new_leaf=
DecCall(strlit "n")One(strlit "htab_new_node") [Var Local(strlit "t")]YZH.
Proof. reflexivity. Qed.
Example leaf_stores_quote:YdL YvA Ya5O=Some 69.
Proof. vm_compute;reflexivity. Qed.
Definition YsD size:=size/8+size mod 8.
Lemma Yghe {F} (s:state 64 F)tab size :
mapped s -> Ya s(strlit "t")tab -> memaddrs s(tab+n2w 0)%w -> Yj s tab 0=panSem.Word(n2w size) ->
size+32<dimword 64 -> Qdx.YbV s YZH(129+96*YsD size).
Proof.
intros Map T Dom Cell Fit r t k E Good W.
replace(129+96*YsD size)with((1+operand_steps(YeB 0))+((1+operand_steps(YeB 8))+(1+((49+96*YsD size)+69))))by
(change(5+(5+(1+(49+96*YsD size+69)))=129+96*YsD size);lia).
eapply Yqr;[|exact E|exact Good|exact W].
intros len Read;rewrite(Ydn _ _ _ _ T Dom Cell)in Read;injection Read as <-.
intros u o h U Ok H;eapply Yqr;[|exact U|exact Ok|exact H].
intros stride _ u2 o2 h2 E2 Ok2 W2;eapply(YGN Y5R Ya5O(49+96*YsD size)69(set_var(strlit "stride")stride(set_var(strlit "klen") (ValWord(n2w size))s)));[exact Map| |exact(Ye7 YvA Yy7 _ _ leaf_stores_quote)|exact E2|exact Ok2|exact W2].
set(st:=set_var(strlit "stride")stride(set_var(strlit "klen") (ValWord(n2w size))s)).
assert(L:Ya st(strlit "klen") (n2w size))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
replace(49+96*YsD size)with(11+(38+96*YsD size))by lia.
exact(Ycjk st YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))size(proj1 Map)L Fit).
Qed.

Lemma Yczn {F} key sh f es q(s t:state 64 F)out k :
evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->
source_work YI(DecCall key sh f es q)s=Some k ->
exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs /\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YI b(set_locals ls(dec_clock s))=Some j /\
let cont:=set_var key val(set_locals(locals s)z)in
evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work YI q cont=Some h /\
k=YI(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(cont:=st)in * end.
destruct(evaluate(q,cont))as[o u]eqn:Q;injection E as -> _.
destruct(YaQ YI b entry)as(j & J);rewrite J in W.
destruct(YaQ YI q cont)as(h & H);rewrite H in W;injection W as <-.
do 9 eexists;repeat split;eassumption || reflexivity.
Qed.
Import QaF Qbd Qa7.
Definition YC0 {F} (s:state 64 F)tab next cap:=
forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->
memaddrs s(tab+n2w off)%w /\ Yj s tab off=panSem.Word w.
End QuL.

Module QcD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QaC QaX Q2H QmG QgP Qbd QgV Qgn QY Qdr Qay QaH QdG Qrp Qdx Qu6.
Open Scope N_scope.
Definition Yd5 {F} (s:state 64 F)tab := Yj s tab 56=panSem.Word(n2w 0).
Lemma Ye2Y {F} (s:state 64 F)tab v :
Ya s(strlit "t")tab -> Yd5 s tab -> eval s(YeB 56)=Some v -> v=ValWord(n2w 0).
Proof.
intros T Root E;unfold YeB in E;cbn[eval]in E;rewrite(Ybc _ _ _ _ T)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yd5,Yj in Root;rewrite Root in E;now injection E.
Qed.
Lemma YfkS {F} (s:state 64 F) : Ya s(strlit "n") (n2w 0) ->
eval s(YAG(strlit "n"))=Some(ValWord(n2w 0)).
Proof. intro N;cbn[YAG eval];rewrite N;reflexivity. Qed.
Lemma Yavo {F} (s t:state 64 F)tab out :
Ya s(strlit "t")tab -> Yd5 s tab ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros T Root E;destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & _u & _ & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(nodes & _v & _ & V & ->).
set(pre:=set_var(strlit "nodes")nodes(set_var(strlit "keybits")bits s))in *.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|apply Yav;[discriminate|exact T]]).
destruct(returned_decl _ _ _ _ _ _ _ V)as(root & z & Read & Body & ->).
pose proof(Ye2Y pre tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))pre)in *.
assert(N:Ya entry(strlit "n") (n2w 0))by apply YaS.
change(evaluate(Seq Yzz(panLang.Return(Var Local(strlit "n"))),entry)=(Some(panSem.Return out),z))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;assert(Off:evaluate(Yzz,entry)=(None,entry))by exact(YbQf _ leaf_body entry(YfkS _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn(panLang.Return _))in Body.
cbn[evaluate_body eval]in Body;rewrite N in Body;destruct(_<=?_)in Body;[now injection Body|discriminate Body].
Qed.
Lemma YfS5 {F} (s:state 64 F)tab :Ya s(strlit "t")tab -> Yd5 s tab ->
Qdx.YbV s(Yh guestFn_htab_find_leaf)24.
Proof.
intros T Root r t k Run Good Work.
eapply(Yqr(strlit "keybits")One YaDs _ s t r k 17);[|exact Run|exact Good|exact Work].
intros bits _ u o h U Ok H;set(one:=set_var(strlit "keybits")bits s)in *.
eapply(Yqr(strlit "nodes")One(YeB 40)_ one u o h 12);[|exact U|exact Ok|exact H].
intros nodes _ v p j V Nt J;set(two:=set_var(strlit "nodes")nodes one)in *.
assert(Tp:Ya two(strlit "t")tab)by(apply Yav;[discriminate|apply Yav;[discriminate|exact T]]).
eapply(Yqr(strlit "n")One(YeB 56)_ two v p j 7);[|exact V|exact Nt|exact J].
intros root Read z o0 q Z G W;pose proof(Ye2Y two tab root Tp Root Read)as ->.
set(entry:=set_var(strlit "n") (ValWord(n2w 0))two)in *.
refine((Ys3 entry Yzz(panLang.Return(Var Local(strlit "n")))4 2 _ _)o0 z q Z G W).
- intros res fin h0 _ _ Work0;rewrite Ybn in Work0;cbn[Yzz work_layer]in Work0;unfold Qa5.Yal in Work0;assert(N:Ya entry(strlit "n") (n2w 0))by apply YaS;rewrite(YfkS entry N)in Work0;now injection Work0 as <-.
- intros mid _ res fin h0 _ _ Work0;rewrite Ybn in Work0;now injection Work0 as <-.
Qed.
End QcD.
