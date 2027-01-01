From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0008 ProofBatch0009 ProofBatch0007 ProofBatch0005.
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
Module Qa2l.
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
Import QT QN QU QQ QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qbt Qpn QbQ Qap Qbf Qa6.
Local Opaque evaluate.
Import QaB QhC Qa6 Qa2P Qdx QfA QSV Qpn Qa2U Qa2k Q7n QcW QaO QO8.
Definition YaVm d:=match first_loop(Yh d)with Some(g,b)=>(g,b)|None=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YaVn d:=match first_loop(snd(YaVm d))with Some(g,b)=>(g,b)|None=>(panLang.Const(n2w 0),panLang.Skip)end.
Definition YaVo callee d:=normal_quote_using(YaTS callee)callee(snd(YaVm d)).
Definition YaVp callee d:=normal_quote_using(fun g b=>option_map(fun n=>(YE(While g b)+n)*23) (YaVo callee d))callee(Yh d).
Lemma YaVq {F} key g b:framed key(While g b)=true -> @acts F key(While g b) (fun w=>w).
Proof.
intros K s w H;destruct(evaluate(While g b,s))as[[r|]t]eqn:E; [destruct r;try exact Logic.I;exfalso;exact(YaIR _ _ _ _ E)|unfold Yvy,Ya;rewrite(Ybf _ _ K _ _ _ E Logic.I);exact H].
Qed.
Lemma YaVr {F} key p q f: @acts F key p(fun w=>w) -> @acts F key q f -> @acts F key(Seq p q)f.
Proof. intros A B;exact(Ya5F _ _ _ _ _ A B). Qed.
Lemma YaVs {F} key p:nested_stride key p=Some 0 -> @acts F key p(fun w=>w).
Proof. intros K s w H;pose proof(@Yhx F key p 0 K s w H)as R;cbn beta in R;rewrite(proj1 WORD_ADD_0)in R;exact R. Qed.
Ltac YaVt:=first[apply YaVq;reflexivity|apply Ya5D;reflexivity|apply YaVs;reflexivity].
Ltac counter_tail:=first[apply Yhx;reflexivity|apply Ya5E;[discriminate|counter_tail]|apply Ya5W;[discriminate|counter_tail]|apply YaVr;[YaVt|counter_tail]].
Lemma YaVu {F} : @acts F(strlit "k") (snd(YaVm guestFn_fq12_mul)) (fun w=>(w+n2w 1)%w).
Proof. cbn[YaVm first_loop Yh guestFn_fq12_mul body snd];counter_tail. Qed.
Lemma YaVv {F} : @acts F(strlit "k") (snd(YaVm guestFn_fq12_sqr)) (fun w=>(w+n2w 1)%w).
Proof. cbn[YaVm first_loop Yh guestFn_fq12_sqr body snd];counter_tail. Qed.
Lemma YaVw {F} key b(w:word 64)price: @acts F key b(fun v=>(v+n2w 1)%w) -> @Yb7 F YE b price ->let guard:=Cmp Lower(Var Local key) (panLang.Const w)in let p:=While guard b in @Yb7 F YE p(YE p+(YE p+price)*w2n w).
Proof.
intros stride paid guard p s r t k M E nt W.
set(rank:=fun st:state 64 F=>w2n w-Yva w2n st key).
apply N.le_trans with(m:=YE p+(YE p+price)*rank s);[|unfold rank;nia].
eapply(Yn7 YE guard b(fun st n=>mapped st/\ n=rank st)price); [|exact(conj M eq_refl)|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz _ Run ok;split;[intros h;exact(paid(dec_clock st)res u h Map Run ok)|].
destruct(lower_true _ _ _ _ G nz)as(x&y&X&Y&LT);injection Y as<-.
pose proof(stride(dec_clock st)x X)as Delta;rewrite Run in Delta.
unfold rank;rewrite(Yxd _ _ _ _ X).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
assert(Next:w2n(x+n2w 1)%w=w2n x+1).
{ unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;pose proof(w2n_lt w);lia. }
exists(w2n w-(w2n x+1));split;[lia|];split;[exact(YI _ _ _ _ Run Map)|].
rewrite(Yxd _ _ _ _ Delta),Next;reflexivity.
Qed.
Definition YaVx:=indexed_address(strlit "a") (strlit "i")32.
Lemma YaVy {F} key p(s t:state 64 F) :mapped s ->evaluate(Dec key(Comb[One;One;One;One]) (panLang.Load(Comb[One;One;One;One])YaVx)p,s)=(None,t) ->exists w,eval s YaVx=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(YdW _ _ _ _ _ _ E)as(v&u&Read&_).
cbn[eval]in Read;destruct(eval s YaVx)as[[[w]| | ]|]eqn:A;try discriminate Read.
exists w;split;[reflexivity|]. unfold mem_load in Read;cbn[mem_load_f]in Read.
destruct(classical_dec(pred_set.IN w(memaddrs s)))as[Loc|]in Read;[|destruct(is_wf_shape _ _)in Read;discriminate Read].
rewrite(proj2 M)in Loc;destruct(YCD _ Loc);lia.
Qed.
Lemma YaVz {F} c n: @Yds F c ->YaVo c guestFn_fq12_mul=Some n -> @Yb7 F YE(snd(YaVm guestFn_fq12_mul))n.
Proof.
intro env;apply YBK;[exact env|].
cbn[YaVm first_loop Yh guestFn_fq12_mul body snd loop_obligations];repeat split.
intros j Q;set(g:=fst(YaVn guestFn_fq12_mul));set(b:=snd(YaVn guestFn_fq12_mul)).
change(YaTS c g b=Some j)in Q;unfold YaTS in Q.
destruct(Ydp c b)as[h|]eqn:H;[|discriminate Q];injection Q as<-.
apply(YaTP g b(strlit "a") (strlit "i")32 h);try reflexivity; [intros s t M E;eapply YaVy;[exact M|exact E]|lia|exact(@Yeg F _ env _ _ H)].
Qed.
Lemma YaW0 {F} c n: @Yds F c ->YaVp c guestFn_fq12_mul=Some n -> @Yb7 F YE(Yh guestFn_fq12_mul)n.
Proof.
intro env;apply YBK;[exact env|].
cbn[Yh guestFn_fq12_mul body loop_obligations];repeat split.
intros j Q;destruct(YaVo c guestFn_fq12_mul)as[h|]eqn:H;[|discriminate Q];injection Q as<-.
exact(@YaVw F(strlit "k") (snd(YaVm guestFn_fq12_mul)) (n2w 23)h YaVu(YaVz c h env H)).
Qed.
Lemma YaW1 {F} c n: @Yds F c ->YaVo c guestFn_fq12_sqr=Some n -> @Yb7 F YE(snd(YaVm guestFn_fq12_sqr))n.
Proof.
intro env;apply YBK;[exact env|].
cbn[YaVm first_loop Yh guestFn_fq12_sqr body snd loop_obligations];repeat split.
intros j Q;set(g:=fst(YaVn guestFn_fq12_sqr));set(b:=snd(YaVn guestFn_fq12_sqr)).
change(YaTS c g b=Some j)in Q;unfold YaTS in Q.
destruct(Ydp c b)as[h|]eqn:H;[|discriminate Q];injection Q as<-.
apply(YaTP g b(strlit "a") (strlit "i")32 h);try reflexivity; [intros s t M E;eapply YaVy;[exact M|exact E]|lia|exact(@Yeg F _ env _ _ H)].
Qed.
Lemma YaW2 {F} c n: @Yds F c ->YaVp c guestFn_fq12_sqr=Some n -> @Yb7 F YE(Yh guestFn_fq12_sqr)n.
Proof.
intro env;apply YBK;[exact env|].
cbn[Yh guestFn_fq12_sqr body loop_obligations];repeat split.
intros j Q;destruct(YaVo c guestFn_fq12_sqr)as[h|]eqn:H;[|discriminate Q];injection Q as<-.
exact(@YaVw F(strlit "k") (snd(YaVm guestFn_fq12_sqr)) (n2w 23)h YaVv(YaW1 c h env H)).
Qed.
Definition YaW3:=187492706844575399752147.
Definition YaW4:=187492706844620113211750.
Example checked_field_products: (YaVp(YaN YaVk)guestFn_fq12_mul,YaVp(YaN YaVk)guestFn_fq12_sqr)= (Some YaW3,Some YaW4).
Proof. vm_compute;reflexivity. Qed.
Definition YaW5:=YaVk|+ (strlit "fq12_mul",YaW3) |+ (strlit "fq12_sqr",YaW4).
Local Opaque Ydp YaVp YaVk.
Lemma YaW6 {F} : @Yds F(YaN YaW5).
Proof.
assert(M:FLOOKUP Yi(strlit "fq12_mul")=Some([(strlit "d",One);(strlit "a",One);(strlit "b",One)],(Yh guestFn_fq12_mul,One)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yi(strlit "fq12_sqr")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_sqr,One)))by(vm_compute;reflexivity).
pose proof(@Ylu F _ _ _ _ _ _ YaVl M(@YaW0 F(YaN YaVk)YaW3 YaVl(f_equal fst checked_field_products)))as first.
exact(@Ylu F _ _ _ _ _ _ first S(@YaW2 F(YaN YaVk)YaW4 YaVl(f_equal snd checked_field_products))).
Qed.
End Qa2l.
Module Qa2m.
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
Import Qa1d QN Qj4 Qa1y Qa1a Qa1z Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg QbQ Qbr Qbf Qa2l.
Definition YaW7:=[strlit "fe_mul";strlit "fe_sqr";strlit "fe_mul_small";strlit "ecp_double";strlit "ecp_add";strlit "ecp_mul";strlit "fq_inv";strlit "bn254_g1_to_bytes";strlit "bn254_g1_add";strlit "bn254_g1_mul";strlit "pre_alt_bn128_add";strlit "pre_alt_bn128_mul"].
Definition YaW8:=List.fold_left Yu6 YaW7 YaW5.
Lemma YaW9 {F} : @Yds F(YaN YaW8).
Proof. apply(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)),YaW6. Qed.
End Qa2m.
Module Qa2n.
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
Import Qa1d QN Qj4 Qa1y Qa1a Qa1z Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg QbQ Qbr QJ1 Qbf Qa2m.
Definition YaWA:=List.map strlit["bn254_init";"fe_set_one";"fq_to_mont";"fq_add";"bn254_parse_g1";"is_zero_bytes";"fq_sub";"fq2_mul";"fe_add";"memeq";"bn254_parse_g2";"fe_is_zero";"fe_eq";"fe_sub";"ecp_is_inf";"fq12_twist";"fq12_cast";"fq_neg";"fe_neg";"ecp_linefunc";"fq12_frob"].
Definition YaWB:=List.fold_left Yu6 YaWA YaW8.
Definition YaWC:=List.fold_left YaKW(List.map strlit["bn254_miller_raw";"fq12_pow_words"])YaWB.
Lemma YaWD {F} : @Yds F(YaN YaWC).
Proof.
apply(Ypn YaKW(fun t=>@Yds F(YaN t)) (@YaKX F)).
apply(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)),YaW9.
Qed.
End Qa2n.
Module Qa2o.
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
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Theorem YaWE {F} (s:state 64 F)a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5:Yi0 s(strlit "a") [a0;a1;a2;a3;a4;a5] ->Yi0 s(strlit "b") [b0;b1;b2;b3;b4;b5] ->exists r0 r1 r2 r3 r4 r5 k,fst(evaluate(Yh guestFn_bls_fp_add_raw,s))=Some(panSem.Return(packed[r0;r1;r2;r3;r4;r5;k])).
Proof.
unfold Yi0;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
destruct(word_add_carry a4 b4 k3)as[r4 k4]eqn:L4.
destruct(word_add_carry a5 b5 k4)as[r5 k5]eqn:L5.
exists r0,r1,r2,r3,r4,r5,k5;cbn[Yh guestFn_bls_fp_add_raw body];fold YaLc.
erewrite(YaM3 _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YlV|YlV|YlV|exact L0].
erewrite(YaM3 _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YlV|YlV|YlV|exact L1].
erewrite(YaM3 _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YlV|YlV|YlV|exact L2].
erewrite(YaM3 _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YlV|YlV|YlV|exact L3].
erewrite(YaM3 _ _ _ _ _ _ a4 b4 k3 r4 k4);[|YlV|YlV|YlV|exact L4].
erewrite(YaM3 _ _ _ _ _ _ a5 b5 k4 r5 k5);[|YlV|YlV|YlV|exact L5].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP YaLd set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa2o.
Module Qa2p.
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
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import Qft QN Qa2o.
Definition six a b c d e f:=packed[a;b;c;d;e;f].
Definition YUU:=Comb[One;One;One;One;One;One].
Definition YaWF:=Comb[One;One;One;One;One;One;One].
Definition YaWG:=six(n2w 13402431016077863595) (n2w 2210141511517208575) (n2w 7435674573564081700) (n2w 7239337960414712511) (n2w 5412103778470702295) (n2w 1873798617647539866).
Local Opaque Yi.
Lemma YaWH name body sh a b c d e f i j k l m n:FLOOKUP Yi name=Some([(strlit "a",YUU);(strlit "b",YUU)],(body,sh)) ->lookup_code Yi name[six a b c d e f;six i j k l m n]=Some(body,(pair_args(strlit "a") (strlit "b") (six a b c d e f) (six i j k l m n),sh)).
Proof.
intro L;unfold lookup_code;rewrite L.
match goal with|- context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T end.
reflexivity.
Qed.
Definition YaWI(res:option(result 64)):=res=Some TimeOut \/exists a b c d e f,res=Some(panSem.Return(six a b c d e f)).
Definition YaWJ key:exp 64:=panLang.RStruct(List.map(YaLm key) [0;1;2;3;4;5]).
Lemma YaWK {F} (s:state 64 F)key a b c d e f k:Yi0 s key[a;b;c;d;e;f;k] ->exists i j l m n o,eval s(YaWJ key)=Some(six i j l m n o).
Proof.
unfold Yi0;intro H;cbn[YaWJ List.map YaLm YaLl YSE eval extra.OPT_MMAP];rewrite H;do 6 eexists;reflexivity.
Qed.
Definition YaWL:=match Yh guestFn_bls_fp_half_can with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YaWM {F} (s:state 64 F)a b c d e f:code s=Yi ->Yi0 s(strlit "x") [a;b;c;d;e;f] ->YaWI(fst(evaluate(YaWL,s))).
Proof.
intros C X;unfold Yi0 in X;change(FLOOKUP(locals s) (strlit "x")=Some(six a b c d e f))in X.
unfold YaWL;cbn[Yh guestFn_bls_fp_half_can body].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];rewrite X,C.
assert(Decl:FLOOKUP Yi(strlit "bls_fp_add_raw")=Some([(strlit "a",YUU);(strlit "b",YUU)],(Yh guestFn_bls_fp_add_raw,YaWF)))by(vm_compute;reflexivity).
assert(Look:lookup_code Yi(strlit "bls_fp_add_raw") [six a b c d e f;YaWG]=Some(Yh guestFn_bls_fp_add_raw,(pair_args(strlit "a") (strlit "b") (six a b c d e f)YaWG,YaWF)))by(apply YaWH,Decl).
cbn[option.OPTION_BIND];match goal with|- context[lookup_code Yi _ ?vs]=>change vs with[six a b c d e f;YaWG]end;rewrite Look.
destruct(clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set(entry:=set_locals(pair_args(strlit "a") (strlit "b") (six a b c d e f)YaWG) (dec_clock s)).
assert(A:Yi0 entry(strlit "a") [a;b;c;d;e;f])by(unfold entry,Yi0,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:FLOOKUP(locals entry) (strlit "b")=Some YaWG)by(unfold entry,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YaWE entry _ _ _ _ _ _ _ _ _ _ _ _ A B)as(i&j&k&l&m&n&carry&R).
destruct(evaluate(Yh guestFn_bls_fp_add_raw,entry))as[ret u]eqn:Run;cbn[fst]in R;subst ret.
match goal with|- context[andb ?x ?y]=>change x with(bool_decide(YaWF=YaWF));change y with(bool_decide(YaWF=YaWF))end.
assert(Shape:bool_decide(YaWF=YaWF)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;cbn[andb].
set(st:=set_var(strlit "s") (packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u)).
assert(S:Yi0 st(strlit "s") [i;j;k;l;m;n;carry])by(unfold Yi0,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];match goal with|- context[eval st ?body]=>change body with(YaWJ(strlit "s"))end.
destruct(YaWK _ _ _ _ _ _ _ _ _ S)as(u0&u1&u2&u3&u4&u5&Shift);rewrite Shift;right;do 6 eexists;reflexivity.
Qed.
Definition YaWN key:=panLang.Call None(strlit "bls_fp_shr1") [Var Local key]:prog 64.
Lemma YaWO {F} (s:state 64 F)key a b c d e f:code s=Yi ->Yi0 s key[a;b;c;d;e;f] ->let res:=fst(evaluate(YaWN key,s))in res=Some TimeOut \/res=Some(panSem.Return(packed(half_limbs[a;b;c;d;e;f]))).
Proof.
intros C X;unfold YaWN;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];unfold Yi0 in X;rewrite X,C.
assert(D:FLOOKUP Yi(strlit "bls_fp_shr1")=Some([(strlit "x",YUU)],(Yh guestFn_bls_fp_shr1,YUU)))by(vm_compute;reflexivity).
assert(L:lookup_code Yi(strlit "bls_fp_shr1") [six a b c d e f]=Some(Yh guestFn_bls_fp_shr1,(FEMPTY|+ (strlit "x",six a b c d e f),YUU))).
{ unfold lookup_code;rewrite D;match goal with|- context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T end;reflexivity. }
cbn[option.OPTION_BIND];change(panSem.RStruct(List.map ValWord[a;b;c;d;e;f]))with(six a b c d e f);rewrite L;destruct(clock s=?0);[left;reflexivity|];rewrite !fix_clock_evaluate.
set(st:=set_locals(FEMPTY|+ (strlit "x",six a b c d e f)) (dec_clock s)).
assert(V:Yi0 st(strlit "x") [a;b;c;d;e;f])by(unfold Yi0,st;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(Yh guestFn_bls_fp_shr1)with(panLang.Return YaLQ).
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];rewrite(YaLT _ _ _ _ _ _ _ V).
change(shape_of(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f]))))with YUU.
change(size_of_sh_with_ctxt(structs st)YUU)with 6.
assert(Sh:bool_decide(YUU=YUU)=true)by(apply bool_decide_spec;reflexivity).
change(6<=?32)with true;cbn iota;change(shape_of(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f]))))with YUU;rewrite Sh;right;reflexivity.
Qed.
Theorem YaWP {F} (s:state 64 F)a b c d e f:code s=Yi ->Yi0 s(strlit "x") [a;b;c;d;e;f] ->YaWI(fst(evaluate(Yh guestFn_bls_fp_half_can,s))).
Proof.
intros C X;change(YaWI(fst(evaluate(Seq(If(YaLo(strlit "x")) (YaWN(strlit "x"))panLang.Skip)YaWL,s)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:exists w,eval s(YaLo(strlit "x"))=Some(ValWord w)).
{ unfold Yi0 in X;cbn[YaLo YSE eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as[w G];rewrite G;cbn[ValWord];destruct(negb _).
- pose proof(YaWO s _ _ _ _ _ _ _ C X)as Half;destruct(evaluate(YaWN(strlit "x"),s))as[res u];cbn[fst]in Half.
destruct Half as[->| ->];[left;reflexivity|right;do 6 eexists;reflexivity].
- rewrite(evaluate_eqn panLang.Skip);exact(YaWM _ _ _ _ _ _ _ C X).
Qed.
End Qa2p.
Module Qa2q.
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
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import QN Qa2p.
Local Opaque Yi evaluate.
Definition YaWQ(v0:v 64):=exists a b c d e f,v0=six a b c d e f.
Definition YaWR {F} (s:state 64 F)key:=exists a b c d e f,Yi0 s key[a;b;c;d;e;f].
Definition YaWS key fn:prog 64:=panLang.Call(Some(Some(Local,key),None))fn[Var Local key].
Lemma YaWT {F} (s t:state 64 F)key fn p a b c d e f out(post:v 64->Prop) :code s=Yi ->FLOOKUP Yi fn=Some([(strlit "x",YUU)],(p,YUU)) ->Yi0 s key[a;b;c;d;e;f] -> (forall st:state 64 F,code st=Yi ->Yi0 st(strlit "x") [a;b;c;d;e;f] ->let res:=fst(evaluate(p,st))in res=Some TimeOut \/exists v0,res=Some(panSem.Return v0) /\ YaWQ v0/\ post v0) ->evaluate(YaWS key fn,s)=(out,t) ->out<>Some TimeOut ->out=None/\ exists v0,locals t=locals s|+ (key,v0) /\ post v0.
Proof.
intros Code D A spec E nt;unfold Yi0 in A;change(FLOOKUP(locals s)key=Some(six a b c d e f))in A.
unfold YaWS in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite A,Code in E.
assert(L:lookup_code Yi fn[six a b c d e f]=Some(p,(FEMPTY|+ (strlit "x",six a b c d e f),YUU))).
{ unfold lookup_code;rewrite D;match goal with|- context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T end;reflexivity. }
cbn[option.OPTION_BIND]in E;rewrite L in E.
destruct(clock s=?0);[injection E as<- _;contradiction|];rewrite fix_clock_evaluate in E.
set(st:=set_locals(FEMPTY|+ (strlit "x",six a b c d e f)) (dec_clock s)).
assert(X:Yi0 st(strlit "x") [a;b;c;d;e;f])by(unfold st,Yi0;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
specialize(spec st Code X).
match type of E with context[evaluate(p,?entry)]=>change entry with st in E end.
destruct(evaluate(p,st))as[r u];cbn[fst]in spec;destruct spec as[->|(v0& -> & (i&j&k&l&m&n& ->) &Post)];[injection E as<- _;contradiction|].
assert(S:bool_decide(shape_of(six i j k l m n)=YUU)=true)by(apply bool_decide_spec;reflexivity).
assert(V:is_valid_value s Local key(six i j k l m n)=true)by(unfold is_valid_value;cbn[lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity).
rewrite S,V in E;injection E as<- <-;split;[reflexivity|exists(six i j k l m n);split;[reflexivity|exact Post]].
Qed.
Definition YaWU key aux:=Seq(YaWS key(strlit "bls_fp_shr1")) (YaWS aux(strlit "bls_fp_half_can")).
Lemma YaWV {F} (s t:state 64 F)key aux a b c d e f out:key<>aux ->code s=Yi ->Yi0 s key[a;b;c;d;e;f] ->YaWR s aux ->evaluate(YaWU key aux,s)=(out,t) ->out<>Some TimeOut ->out=None/\ Yi0 t key(half_limbs[a;b;c;d;e;f]) /\ YaWR t aux/\ forall z,z<>key ->z<>aux ->FLOOKUP(locals t)z=FLOOKUP(locals s)z.
Proof.
intros Diff Code X(i&j&k&l&m&n&Aux)E nt.
unfold YaWU in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaWS key(strlit "bls_fp_shr1"),s))as[r u]eqn:Run.
assert(Nr:r<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
assert(D:FLOOKUP Yi(strlit "bls_fp_shr1")=Some([(strlit "x",YUU)],(Yh guestFn_bls_fp_shr1,YUU)))by(vm_compute;reflexivity).
destruct(YaWT s u key _ _ a b c d e f r(fun v=>v=packed(half_limbs[a;b;c;d;e;f]))Code D X)as(-> &v&Lu& ->);[|exact Run|exact Nr|].
{ intros st Cs V;change(Yh guestFn_bls_fp_shr1)with(panLang.Return YaLQ).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite(YaLT _ _ _ _ _ _ _ V).
right;eexists;split;[reflexivity|split;[do 6 eexists;reflexivity|reflexivity]]. }
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
assert(Au:Yi0 u aux[i;j;k;l;m;n])by(unfold Yi0;rewrite Lu,FLOOKUP_UPDATE;destruct(decide _);congruence||exact Aux).
assert(H:FLOOKUP Yi(strlit "bls_fp_half_can")=Some([(strlit "x",YUU)],(Yh guestFn_bls_fp_half_can,YUU)))by(vm_compute;reflexivity).
destruct(YaWT u t aux _ _ i j k l m n out YaWQ Cu H Au)as(-> &v&Lt&i' &j' &k' &l' &m' &n' & ->);[|exact E|exact nt|].
{ intros st Cs V;destruct(YaWP _ _ _ _ _ _ _ Cs V)as[Z|(p&q&h&g&x&y&Ret)];[left;exact Z|right;eexists;split;[exact Ret|split;do 6 eexists;reflexivity]]. }
split;[reflexivity|];split.
- unfold Yi0;rewrite Lt,Lu,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||reflexivity.
- split;[exists i',j',k',l',m',n';unfold Yi0;rewrite Lt,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity|].
intros z K A;rewrite Lt,Lu,!FLOOKUP_UPDATE;destruct(decide _);[congruence|destruct(decide _);congruence].
Qed.
End Qa2q.
Module Qa2r.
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
Import Qa1d Qa1e Qa1f.
Local Opaque evaluate.
Import QN Qa2p.
Local Opaque Yi evaluate.
Import Qa2q Qj4.
Definition YaWW(v0:v 64):=exists a b c d e f k,v0=packed[a;b;c;d;e;f;k].
Definition YaWX key:exp 64:=panLang.RStruct(List.map(YSE key) [0;1;2;3;4;5]).
Lemma YaWY {F} (s:state 64 F)key a b c d e f k:Yi0 s key[a;b;c;d;e;f;k] ->eval s(YaWX key)=Some(six a b c d e f).
Proof. unfold Yi0;intro H;cbn[eval YaWX List.map extra.OPT_MMAP YSE];rewrite H;reflexivity. Qed.
Ltac seven_rows d st t w E:=let Q:=fresh in pose proof(YaLb(Yh d)eq_refl st t w E)as Q;cbn[Yh d body]in Q;fold YaLc in Q;do 6(let lo:=fresh "lo" in let hi:=fresh "hi" in apply YaMP in Q;destruct Q as(lo&hi&Q));cbn[row_result eval extra.OPT_MMAP YaLd set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;injection Q as<-;do 7 eexists;reflexivity.
Lemma YaWZ {F} (s t:state 64 F)d w: (d=guestFn_bls_fp_sub_raw \/d=guestFn_bls_fp_add_raw) ->evaluate(Yh d,s)=(Some(panSem.Return w),t) ->YaWW w.
Proof. intros[->| ->]E;[seven_rows guestFn_bls_fp_sub_raw s t w E|seven_rows guestFn_bls_fp_add_raw s t w E]. Qed.
Lemma YaWa table(f:mlstring) (args:list(v 64))p(ls:fmap mlstring(v 64)) (sh:panLang.shape)params(body:prog 64)shape:FLOOKUP table f=Some(params,(body,shape)) ->lookup_code table f args=Some(p,(ls,sh)) ->p=body.
Proof. intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= ->_ _];reflexivity|discriminate]. Qed.
Lemma YaWb {F} (s t:state 64 F)d f(args:list(v 64))p ls sh w: (d=guestFn_bls_fp_sub_raw/\ f=strlit "bls_fp_sub_raw" \/d=guestFn_bls_fp_add_raw/\ f=strlit "bls_fp_add_raw") ->lookup_code Yi f args=Some(p,(ls,sh)) ->evaluate(p,s)=(Some(panSem.Return w),t) ->YaWW w.
Proof.
intros Choice L E;assert(D:FLOOKUP Yi f=Some([(strlit "a",YUU);(strlit "b",YUU)],(Yh d,YaWF)))by(destruct Choice as[[-> ->]|[-> ->]];vm_compute;reflexivity).
rewrite(YaWa _ _ _ _ _ _ _ _ _ D L)in E;apply(YaWZ s t d w);[tauto|exact E].
Qed.
Lemma YaWc {F} (s t:state 64 F)w:code s=Yi ->evaluate(Yh guestFn_bls_fp_sub,s)=(Some(panSem.Return w),t) ->YaWQ w.
Proof.
intros C Run;cbn[Yh guestFn_bls_fp_sub body]in Run.
destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ w eq_refl))Run)as(args&p&ls&sh&raw&u&last&A&L&Sub&Tail&End).
rewrite C in L;destruct(YaWb _ _ _ _ _ _ _ _ _(or_introl(conj eq_refl eq_refl))L Sub)as(a&b&c&d&e&f&k& ->).
set(entry:=set_var(strlit "d") (packed[a;b;c;d;e;f;k]) (set_locals(locals s)u))in*.
assert(V:Yi0 entry(strlit "d") [a;b;c;d;e;f;k])by(unfold entry,Yi0;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;match type of Tail with context[eval entry ?x]=>change x with(YaWX(strlit "d"))in Tail end.
rewrite(YaWY _ _ _ _ _ _ _ _ _ V)in Tail;destruct(bool_decide _)in Tail;[|discriminate Tail].
match type of Tail with context[evaluate(Seq _ _,?st)]=>set(mid:=st)in*end.
match type of Tail with context[evaluate(?q,mid)]=>destruct(evaluate(q,mid))as[res final]eqn:SeqRun end;injection Tail as ->_;rename SeqRun into Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval mid _)as[[[z]| | ]|];try discriminate Tail.
destruct(negb _)in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail.
assert(T:FLOOKUP(locals mid)(strlit "t")=Some(six a b c d e f))by(unfold mid;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite T in Tail;destruct(_<=?_)in Tail;[injection Tail as<- _;do 6 eexists;reflexivity|discriminate Tail].
- rewrite(evaluate_eqn panLang.Skip)in Tail.
destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ w eq_refl))Tail)as(args' &p' &ls' &sh' &sum&u' &last' &A' &L' &Add&Ret&End').
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C).
rewrite Cm in L';destruct(YaWb _ _ _ _ _ _ _ _ _(or_intror(conj eq_refl eq_refl))L' Add)as(i&j&h&l&m&n&carry& ->).
set(exit_:=set_var(strlit "s") (packed[i;j;h;l;m;n;carry]) (set_locals(locals mid)u'))in*.
assert(S:Yi0 exit_(strlit "s") [i;j;h;l;m;n;carry])by(unfold exit_,Yi0;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;match type of Ret with context[eval exit_ ?x]=>change x with(YaWX(strlit "s"))in Ret end.
rewrite(YaWY _ _ _ _ _ _ _ _ _ S)in Ret;destruct(_<=?_)in Ret;[injection Ret as<- _;do 6 eexists;reflexivity|discriminate Ret].
Qed.
End Qa2r.
Module Qa2s.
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
Import Qa1d QN Qj4 Qa1y Qa1a Qa1z Qap Qbt Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg QbQ Qbr QJ1 Qpn Qbf Qa2m Qa2n Qmv QqJ Qa1Z QbZ QBL.
Fixpoint YaWd(p:prog 64) :nat:=match p with|Dec _ _ _(Seq(While _ _)_) =>O|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>S(YaWd q) |_=>O end.
Fixpoint suffix_at depth(p:prog 64) :=match depth with|O=>p|S k=>match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>suffix_at k q|_=>p end end.
Fixpoint prefix_price c depth(p:prog 64) :option N:=match depth with|O=>Some 0|S k=>match p with|Dec _ _ e q=>YiK(1+operand_steps e) (prefix_price c k q) |DecCall _ _ f _ q=>YiK(YE p) (YnW(c f) (prefix_price c k q)) |Seq a q=>YiK 1(YnW(Ydp c a) (prefix_price c k q)) |_=>None end end.
Lemma prefix_price_sound {F} c: @Yds F c ->forall depth p n,prefix_price c depth p=Some n ->forall m,@Yb7 F YE(suffix_at depth p)m -> @Yb7 F YE p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n Q m tail;[injection Q as<-;exact tail|].
destruct p;cbn[prefix_price]in Q;try discriminate Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as<-.
intros st r t k M E ok W.
eapply N.le_trans;[apply(Ypt m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V u o h;exact(IH p j J m tail(set_var m0 v st)o u h M).
- destruct(Ydp c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:B;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as<-.
intros st r t k M E ok W;eapply N.le_trans;[refine(YGr p1 p2 a(b+m)st M _(IH p2 b B m tail)r t k E ok W)|change(1+(a+(b+m))<=1+(a+b)+m);lia].
intros o u h;exact(Yeg c env _ _ A st o u h M).
- destruct(c _)as[a|]eqn:A,(prefix_price c depth p)as[b|]eqn:B;try discriminate Q.
injection Q as<-;intros st r t k M E ok W;eapply N.le_trans;[refine(YaKp _ _ _ _ p a(b+m)st(fun _=>True)M _ _ r t k E ok W)|lia].
+intros ps pc rt ls L;split;[|auto];intros o u h;exact(env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M).
+intros u ls Mu _ o z h;exact(IH p b B m tail(set_locals ls u)o z h Mu).
Qed.
Definition YaWe:=Yh guestFn_bn254_miller_raw.
Definition YaWf:=YaWd YaWe.
Definition YaWg:=suffix_at YaWf YaWe.
Definition YaWh:=match YaWg with|Dec _ _ _(Seq(While _(Seq _ rest))tail)=>(rest,tail) |_=>(panLang.Skip,panLang.Skip)end.
Definition YaWi:=strlit "i".
Definition YaWj:=let c:=YaN YaWB in(prefix_price c YaWf YaWe,Ydp c(Seq(YxZ YaWi) (fst YaWh)),Ydp c(snd YaWh)).
Example checked_miller_prices:YaWj=(Some 2490310462783528675460,Some 4087471791454312847289541034237381046874968,Some 1729314988692209284054435833330452422928999).
Proof. vm_compute;reflexivity. Qed.
Definition YaWk:=263327509641768231510587552334985622951602674.
Local Opaque Ydp prefix_price YaW8 YaN.
Theorem YaWl {F}: @Yb7 F YE YaWe YaWk.
Proof.
pose proof(f_equal(fun v:option N*option N*option N=>fst(fst v))checked_miller_prices)as P.
pose proof(f_equal(fun v:option N*option N*option N=>snd(fst v))checked_miller_prices)as B.
pose proof(f_equal(@snd(option N*option N) (option N))checked_miller_prices)as T.
change(prefix_price(YaN YaWB)YaWf YaWe=Some 2490310462783528675460)in P.
assert(env:@Yds F(YaN YaWB))by(apply(Ypn Yu6(fun t=>@Yds F(YaN t)) (@YKD F)),YaW9).
apply(@prefix_price_sound F _ env YaWf YaWe _ P(2+(1+((4+(4+4087471791454312847289541034237381046874968)*64)+1729314988692209284054435833330452422928999)))).
change(@Yb7 F YE(Dec YaWi One(panLang.Const(n2w 64)) (Seq(While(positive_guard YaWi) (Seq(YxZ YaWi) (fst YaWh))) (snd YaWh))) (2+(1+((4+(4+4087471791454312847289541034237381046874968)*64)+1729314988692209284054435833330452422928999)))).
apply(YaKs YaWi One(n2w 64) (fst YaWh) (snd YaWh)4087471791454312847289541034237381046874968 1729314988692209284054435833330452422928999).
- vm_compute;reflexivity.
- exact(Yeg _ env _ _ B).
- exact(Yeg _ env _ _ T).
Qed.
Definition YaWm:=YaWC|+ (strlit "bn254_miller_raw",YaWk).
Local Opaque YaWC.
Theorem YaWn {F} : @Yds F(YaN YaWm).
Proof.
apply(Ylu YaWC(strlit "bn254_miller_raw") (List.map(fun k=>(strlit k,One)) ["fnum";"fden";"Q";"P"])YaWe One YaWk).
- exact YaWD.
- unfold YaWe. vm_compute;reflexivity.
- exact YaWl.
Qed.
End Qa2s.
Module Qa2t.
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
Import Qa1d Qa1e.
Local Opaque evaluate.
Import lemmas.
Import Qa1y Qj4.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import asm.
Import Qa28 Qj4.
Definition small_word v bound:=exists w:word 64,v=ValWord w/\ w2n w<=bound.
Lemma YaWo {F} (s t:state 64 F)args p ls sh v:code s=Yi ->lookup_code(code s) (strlit "bit_length64")args=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->small_word v 64.
Proof.
intros C L E;unfold lookup_code in L;rewrite C in L.
assert(D:FLOOKUP Yi(strlit "bit_length64")=Some([(nx,One)],(Yh guestFn_bit_length64,One)))by(vm_compute;reflexivity).
rewrite D in L.
match type of L with context[if ?chk then _ else _]=>destruct chk eqn:Check in L end;[|discriminate L].
injection L as P LS Sh;subst p ls sh.
apply Bool.andb_true_iff in Check as[_ Check];apply bool_decide_spec in Check.
destruct args as[|x[|y more]];try solve[inversion Check|inversion Check;subst;match goal with H:list.LIST_REL _[] (_::_) |- _=>inversion H end].
inversion Check as[|a b xs ys Fe R];subst;cbn in Fe;destruct x as[[x]| | ];try discriminate Fe.
refine(YaQU _ _ x _ _ E).
change(FLOOKUP(FEMPTY|+ (nx,ValWord x))nx=Some(ValWord x));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YaWp key offset:prog 64:=panLang.Return(Op Add[panLang.Const(n2w offset);Var Local key]).
Definition YaWq key e offset:=DecCall key One(strlit "bit_length64") [e] (YaWp key offset).
Lemma YaWr {F} key e offset(s t:state 64 F)r:code s=Yi ->offset<=192 ->evaluate(YaWq key e offset,s)=(r,t) ->r<>None/\ (forall v,r=Some(panSem.Return v) ->small_word v 256).
Proof.
intros C Cap E;split.
- intro Z;subst r;destruct(YSc _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args&p&ls&sh&ret&u&last&A&L&Run&Tail&End).
unfold YaWp in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;destruct(eval _ _)in Tail;[destruct(_<=?_)in Tail|];discriminate.
- intros v ->;destruct(YSc _ _ _ _ _ _ _ _(or_intror(ex_intro _ v eq_refl))E)as(args&p&ls&sh&ret&u&last&A&L&Run&Tail&End).
destruct(YaWo _ _ _ _ _ _ _ C L Run)as(w& -> &Small).
unfold YaWp in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;destruct(decide(key=key));[|congruence].
change((Some(panSem.Return(ValWord(n2w offset+(w+n2w 0))%w)),empty_locals(set_var key(ValWord w) (set_locals(locals s)u)))=(Some(panSem.Return v),last))in Tail.
injection Tail as<- _;eexists;split;[reflexivity|rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite !N.mod_small by lia;lia].
Qed.
Definition YaWs key e offset tail:=Seq(If(Cmp NotEqual e(panLang.Const(n2w 0))) (YaWq key e offset)panLang.Skip)tail.
Lemma YaWt {F} key e offset tail(s t:state 64 F)v:code s=Yi ->offset<=192 -> (evaluate(tail,s)=(Some(panSem.Return v),t) ->small_word v 256) ->evaluate(YaWs key e offset tail,s)=(Some(panSem.Return v),t) ->small_word v 256.
Proof.
intros C Cap Next E;unfold YaWs in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp NotEqual _ _))as[[[w]| | ]|];try discriminate E;destruct(negb _)in E.
- destruct(evaluate(YaWq key e offset,s))as[out u]eqn:B;destruct(YaWr _ _ _ _ _ _ C Cap B)as[NZ Post].
destruct out as[r|];[injection E as ->_;exact(Post _ eq_refl)|contradiction].
- rewrite(evaluate_eqn panLang.Skip)in E;exact(Next E).
Qed.
Lemma YaWu {F} e(s t:state 64 F)v:code s=Yi ->evaluate(panLang.Call None(strlit "bit_length64") [e],s)=(Some(panSem.Return v),t) ->small_word v 256.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[args|];[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate|];injection E as ->_.
destruct(YaWo s u args p ls sh v C L Run)as(w& -> &W);exists w;split;[reflexivity|lia].
Qed.
Theorem YaWv {F} (s t:state 64 F)v:code s=Yi ->evaluate(Yh guestFn_u256_bit_length,s)=(Some(panSem.Return v),t) ->small_word v 256.
Proof.
intro C;let field:=fun k=>constr:(YSE(strlit "a")k)in let d3:=field constr:(3)in let d2:=field constr:(2)in let d1:=field constr:(1)in let d0:=field constr:(0)in change(Yh guestFn_u256_bit_length)with(YaWs(strlit "n3")d3 192(YaWs(strlit "n2")d2 128(YaWs(strlit "n1")d1 64(panLang.Call None(strlit "bit_length64") [d0])))).
do 3(apply YaWt;[exact C|lia|]);apply YaWu,C.
Qed.
End Qa2t.
Module Qa2u.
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
Import Qa1d QN QQ Qft Qj4 Qa1y Qa1a Qa1z Qap Qbt Qb4 Qa1c.
Local Opaque evaluate Yi.
Import Qa2j Qmg QbQ Qbr Qpn Qbf Qa2m Qa2n QbZ Qa2r Qft Qa2s Qa2t QcW Qdx QU Qbt Qap Qaz Qmv QqJ Qh0 QQ.
Import lemmas.
Import asm.
Definition YaWw:=Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "len")):exp 64.
Definition YaWx:=Yh guestFn_ecp_mul.
Definition YaWy:=suffix_at 6 YaWx.
Definition YaWz:=match YaWy with DecCall _ _ _ _(Dec _ _ _(Seq(While _ b)tail))=>(b,tail)|_=>(panLang.Skip,panLang.Skip)end.
Definition YaX0:=While YaWw(fst YaWz).
Lemma YaX1 {F} b price(len:word 64):nested_stride(strlit "i")b=Some 1 ->nested_stride(strlit "len")b=Some 0 -> @Yb7 F YE b price ->w2n len<=256 ->let loop:=While YaWw b in forall(s:state 64 F),mapped s ->Ya s(strlit "len")len ->Qb4.Ybr s loop(YE loop+(YE loop+price)*256).
Proof.
intros I L Pay Cap loop s M H r t k E ok W.
set(rank:=fun st:state 64 F=>w2n len-Yva w2n st(strlit "i")).
eapply N.le_trans with(m:=YE loop+(YE loop+price)*rank s).
- eapply(Yn7 YE YaWw b(fun st j=>mapped st/\ Ya st(strlit "len")len/\ j=rank st)price);[|exact(conj M(conj H eq_refl))|exact E|exact ok|exact W].
intros st j v z u(Map&Len& ->)G NZ Clock Run nt;split;[intro h;exact(Pay(dec_clock st)_ _ h Map Run nt)|].
destruct(lower_true _ _ _ _ G NZ)as(w&upper&Wi&Lu&Lt).
change(eval st(Var Local(strlit "len"))=Some(ValWord upper))in Lu;cbn[eval]in Lu;unfold Ya in Len;rewrite Len in Lu;injection Lu as<-.
assert(P:0<rank st)by(unfold rank;rewrite(Yxd _ _ _ _ Wi);lia).
destruct z as[z|];[destruct z|];try exact P.
1:{ pose proof(Yhx _ _ _ I(dec_clock st)w Wi)as Bad;rewrite Run in Bad;contradiction. }
pose proof(Yhx _ _ _ I(dec_clock st)w Wi)as New;pose proof(Yhx _ _ _ L(dec_clock st)len Len)as Keep;rewrite Run in New,Keep;rewrite(proj1 WORD_ADD_0)in Keep;exists(rank u);split;[unfold rank;rewrite(Yxd _ _ _ _ Wi),(Yxd _ _ _ _ New);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(change(w2n w+1<18446744073709551616);lia);lia|split;[exact(YI _ _ _ _ Run Map)|auto]].
- apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Definition YaX2 c:=(prefix_price c 6 YaWx,c(strlit "u256_bit_length"),Ydp c(fst YaWz),Ydp c(snd YaWz)).
Definition YaX3 c:=match YaX2 c with(Some pre,Some call,Some each,Some tail)=>let loop:=YE YaX0 in Some(pre+(YE YaWy+(call+(2+(1+((loop+(loop+each)*256)+tail))))))|_=>None end.
Lemma YaX4 {F} c n:@Yds F c ->YaX3 c=Some n -> @Yb7 F YE YaWx n.
Proof.
intros env;unfold YaX3,YaX2;destruct(prefix_price c 6 YaWx)as[pre|]eqn:P;[|discriminate]. destruct(c(strlit "u256_bit_length"))as[call|]eqn:C;[|discriminate]. destruct(Ydp c(fst YaWz))as[each|]eqn:B;[|discriminate]. destruct(Ydp c(snd YaWz))as[tail|]eqn:T;[|discriminate].
intros[= <-];apply(@prefix_price_sound F _ env 6 YaWx _ P).
intros s r t k M;change(suffix_at 6 YaWx)with(DecCall(strlit "len")One(strlit "u256_bit_length") [Var Local(strlit "n")] (Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq YaX0(snd YaWz)))).
refine(YaPY s _ _ _ _ _ call _ M _ r t k).
intros args p ls sh A L entry;assert(D:FLOOKUP Yi(strlit "u256_bit_length")=Some([(strlit "a",Yht)],(Yh guestFn_u256_bit_length,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in L;pose proof(YaWa _ _ _ _ _ _ _ _ _ D L)as Eq;subst p.
split;[intros o u h;exact(env _ _ _ _ _ D C entry o u h M)|].
intros v u Run;destruct(YaWv entry u v(proj1 M)Run)as(len& -> &Cap).
set(st:=set_var(strlit "len") (ValWord len) (set_locals(locals s)u)).
intros o z h U good H;refine(Ypt _ _ _ _ _ _ _ _ _ _ U good H);intros i Init last out j;injection Init as<-.
set(mid:=set_var(strlit "i") (ValWord(n2w 0))st).
assert(Mm:mapped mid)by exact(YI _ entry u _ Run M).
apply(YGr YaX0(snd YaWz)_ tail mid Mm);[|exact(@Yeg F _ env _ _ T)].
apply(YaX1(fst YaWz)each len eq_refl eq_refl(@Yeg F _ env _ _ B)Cap mid Mm).
unfold mid,st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YaX5:=523196389306152043533814837175263885871348626.
Example checked_scalar_work:YaX3(YaN YaWB)=Some YaX5.
Proof. vm_compute;reflexivity. Qed.
Definition YyT:=YaWm|+ (strlit "ecp_mul",YaX5).
Local Opaque YaX3 Ydp YaN YaW8 YaWC.
Lemma YY2 {F}:@Yds F(YaN YyT).
Proof.
assert(D:FLOOKUP Yi(strlit "ecp_mul")=Some([(strlit "fld",One);(strlit "out",One);(strlit "pt",One);(strlit "n",Yht)],(YaWx,One)))by(vm_compute;reflexivity).
assert(Env:@Yds F(YaN YaWB))by(apply(Ypn Yu6(fun m=>@Yds F(YaN m)) (@YKD F)),YaW9).
exact(@Ylu F YaWm _ _ _ _ _ YaWn D(@YaX4 F _ _ Env checked_scalar_work)).
Qed.
End Qa2u.
Module Qa2v.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1z Qa2P Qa2Y Qa2a Qa6 QfR Qa0c.
Import byte alignment.
Import Qa2i QPd.
Import QPf QQ.
Definition YaX6 {F} (s:state 64 F)dst src qbase n lead inverse:=mapped s/\ Ya s(strlit "r0")dst/\ Ya s(strlit "r1")src/\ Ya s(strlit "q")qbase/\ Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse/\ Ywm s src n lead/\ YTq s dst/\ YTq s src/\ YzN s dst.
Definition YaX7 {F} (s:state 64 F)dst fuel:= (fuel=0/\ Ya s(strlit "d0") (n2w 0-n2w 1)%w) \/exists d,d<13/\ fuel=d+1/\ Ya s(strlit "d0") (n2w d) /\ YXQ s dst(d+1).
Lemma YaX8 {F} (s:state 64 F)dst fuel n flag:n<13 ->YaX7 s dst fuel ->Ya s(strlit "d1") (n2w n) ->eval s YSI=Some(ValWord flag) ->flag<>n2w 0 ->exists d,n<=d<13/\ fuel=d+1/\ Ya s(strlit "d0") (n2w d) /\ YXQ s dst(d+1).
Proof.
intros Nn Pos Nw G NZ;cbn[YSI eval]in G;rewrite Nw in G.
destruct Pos as[(_&Dw)|(d&D&Rank&Dw&High)];rewrite Dw in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs in G.
- change(Zs(n2w 0-n2w 1:word 64)%w)with(-1)%Z in G.
unfold Zs in G;rewrite w2n_n2w,N.mod_small in G by(change(n<18446744073709551616);lia).
destruct(N.leb_spec(INT_MIN 64)n);[change(9223372036854775808<=n)in H;lia|].
destruct(Z.ltb_spec(-1) (Z.of_N n));[injection G as<-;contradiction|lia].
- unfold Zs in G;rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 d);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N d) (Z.of_N n));[injection G as<-;contradiction|exists d;repeat split;assumption||lia].
Qed.
End Qa2v.
Module Qtv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2B Qft QN QT Qj4 Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qft Qa1z Qh0 Qa2P Qa2U Qa2Y Qa6 Qdx QaO QcG QfR Qa2c Qa0c.
Import byte alignment.
Import QPe Qbf Qbt Qap Qaz Qb4 QQ QbQ QcG QlO QqJ QbZ Qa2T.
Definition YaX9:=option_map(fun body=>let g:=YE YaUV in 2+(1+((g+(g+body)*13)+2))) (Ydp(YaN YaTN) (snd YLo)).
Lemma YaXA {F} (s:state 64 F)n body: @Yb7 F YE(snd YLo)body ->mapped s ->Ya s(strlit "db") (n2w n) ->Ya s(strlit "i") (n2w 0) ->n<13 ->Qb4.Ybr s YaUV(YE YaUV+(YE YaUV+body)*13).
Proof.
intros Paid M Db I Cap r t k E Nt W.
set(P:=fun(st:state 64 F)fuel=>mapped st/\ Ya st(strlit "db") (n2w n) /\ exists i,i<=n+1/\ Ya st(strlit "i") (n2w i) /\ fuel=n+1-i).
eapply N.le_trans with(m:=YE YaUV+(YE YaUV+body)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
eapply(Yn7 YE(fst YLo) (snd YLo)P body);[|split;[exact M|split;[exact Db|exists 0;repeat split;assumption||lia]]|exact E|exact Nt|exact W].
intros st fuel flag out u(Ms&D&i&Room&Id& ->)G NZ Live Run Good.
rewrite(YaUW st n i D Id Cap ltac:(lia))in G;destruct(N.leb_spec i n)as[Active|Over];[|injection G as<-;contradiction].
split;[intros h H;exact(Paid(dec_clock st)out u h Ms Run Good H)|].
destruct out as[res|];[destruct res;try lia;exfalso;exact(YiD(snd YLo)eq_refl(dec_clock st)u _ Run)|].
exists(n+1-(i+1));split;[lia|split;[exact(YI _ _ _ _ Run Ms)|]].
split;[unfold Ya;rewrite(Ybf(strlit "db") (snd YLo)eq_refl _ _ _ Run Logic.I);exact D|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(Yhx(strlit "i") (snd YLo)1 eq_refl(dec_clock st) (n2w i)Id)as Next;rewrite Run in Next;rewrite<-word_add_n2w;exact Next.
Qed.
Theorem YaXB {F} (s:state 64 F)n price:YaX9=Some price ->mapped s ->Ya s(strlit "db") (n2w n) ->n<13 ->Qb4.Ybr s(Yh guestFn_fq_poly_submul)price.
Proof.
unfold YaX9;destruct(Ydp _ _)as[b|]eqn:B;[|discriminate];intros[= <-]M Db Cap.
set(cost:=YE YaUV+(YE YaUV+b)*13).
refine(YaPe(strlit "i")One(panLang.Const(n2w 0)) (Seq YaUV(panLang.Return(panLang.Const(n2w 0))))s(1+(cost+2))_).
intros v[= <-]_;apply YGr;[exact M| |].
- apply(YaXA(set_var(strlit "i") (ValWord(n2w 0))s)n b(@Yeg F _ YaTO _ b B)M);[| |exact Cap];unfold Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity.
- exact(@Yeg F Yta Yvz(panLang.Return(panLang.Const(n2w 0)))2 eq_refl).
Qed.
Example checked_bounded_submul:YaX9=Some 44027.
Proof. vm_compute;reflexivity. Qed.
Lemma YaXC {F} (s:state 64 F)f args price: (forall vs p ls sh,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(p,(ls,sh)) ->Qb4.Ybr(set_locals ls(dec_clock s))p price) ->let call:prog 64:=panLang.Call(Some(None,None))f args in Qb4.Ybr s call(YE call+price).
Proof.
intros Bound call r t k E Nt W;unfold call in E,W;rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as<-;change(YE call+0<=YE call+price);lia].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|injection W as<-;change(YE call+0<=YE call+price);lia];destruct(clock s=?0);[injection W as<-;change(YE call+0<=YE call+price);lia|].
rewrite fix_clock_evaluate in E;set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(p,entry))as[out u]eqn:R;assert(Ok:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB YE p entry)as[h H];rewrite H in W.
pose proof(Bound _ _ _ _ eq_refl L out u h R Ok H)as Cost.
destruct out as[res|];[destruct res|];injection W as<-;change(YE call+(h+0)<=YE call+price);lia.
Qed.
Lemma YaXD {F} (s:state 64 F)n:mapped s ->n<13 ->Ya s(strlit "d1") (n2w n) ->Qb4.Ybr s YaVP(YE YaVP+44027).
Proof.
intros M Cap D1;apply YaXC;intros vs p ls sh A L.
cbn[extra.OPT_MMAP]in A.
change(eval s(Var Local(strlit "d1")))with(FLOOKUP(locals s)(strlit "d1"))in A;rewrite D1 in A.
destruct(eval s(Var Local(strlit "r0"))), (eval s(Var Local(strlit "r1"))), (eval s(Var Local(strlit "cf"))), (eval s(Op Sub[Var Local(strlit "d0");Var Local(strlit "d1")]));try discriminate A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",Yht);(strlit "s",One);(strlit "db",One)],(Yh guestFn_fq_poly_submul,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YaXB _ n _ checked_bounded_submul);[exact M|reflexivity|exact Cap].
Qed.
End Qtv.
Module Qk3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QQ Qa1L Qb4 Qbf Qap.
Open Scope N_scope.
Definition YaXE d:=let callee:=fun _:mlstring=>@None N in let p:=Yh d in let rate:=YaIe callee p in if rate_checks rate callee p then option_map(fun base=>(base,rate)) (YaIa callee p)else None.
Definition scan_steps base rate size:=base+rate*(size/8+size mod 8).
Theorem YaXF {F} d base rate(s:state 64 F)size:Ya0e d ->YaXE d=Some(base,rate) ->mapped s ->size+32<dimword 64 ->Ya s(strlit "n") (n2w size) ->Qb4.Ybr s(Yh d) (scan_steps base rate size).
Proof.
intros Shape Cal M Fit N r t k E Nt W;unfold YaXE in Cal.
destruct(rate_checks _ _ _)eqn:C in Cal;try discriminate Cal;destruct(YaIa _ _)as[b|]eqn:B in Cal;try discriminate Cal;injection Cal as<- <-.
assert(Env:@Yds F(fun _=>None))by(intros f args p sh n _ Bad;discriminate Bad).
pose proof(YaId _ _ Env _ _ C B s r t k M E Nt W)as Work.
pose proof(Ya0f d s size Shape Fit N)as Count;rewrite E,Ya0g in Count;cbn[snd]in Count.
unfold scan_steps;eapply N.le_trans;[exact Work|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
Example checked_scan_calibrations: (YaXE guestFn_memzero,YaXE guestFn_memcpy)=(Some(36,65),Some(38,96)).
Proof. vm_compute;reflexivity. Qed.
Import Qtv.
Lemma YaXG {F} (s:state 64 F)dst len size:mapped s ->eval s len=Some(ValWord(n2w size)) ->size+32<dimword 64 ->let p:=panLang.Call(Some(None,None)) (strlit "memzero") [dst;len]in Qb4.Ybr s p(YE p+scan_steps 36 65 size).
Proof.
intros M Len Fit p;apply YaXC;intros vs b ls sh Args L.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s dst)in Args;try discriminate Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj1 scan_code_lookup)in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YaXF guestFn_memzero 36 65);[exact(proj2 actual_scans)|exact(f_equal fst checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
Lemma YaXH {F} (s:state 64 F)dst src len size:mapped s ->eval s len=Some(ValWord(n2w size)) ->size+32<dimword 64 ->let p:=panLang.Call(Some(None,None)) (strlit "memcpy") [dst;src;len]in Qb4.Ybr s p(YE p+scan_steps 38 96 size).
Proof.
intros M Len Fit p;apply YaXC;intros vs b ls sh Args L.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s dst),(eval s src)in Args;try discriminate Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(proj2 scan_code_lookup)in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YaXF guestFn_memcpy 38 96);[exact(proj1 actual_scans)|exact(f_equal snd checked_scan_calibrations)|exact M|exact Fit|reflexivity].
Qed.
End Qk3.
Module QvU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT Qk3 Qbt Qap QbR QbZ Qbf QqJ Qmv Qaz.
Open Scope N_scope.
Definition YaXI(p:prog 64):option N:=let price b r(w:word 64):=if w2n w+32<? dimword 64 then Some(YE p+scan_steps b r(w2n w))else None in match p with|panLang.Call(Some(None,None))f[dst;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memzero")then price 36 65 n else None|_=>None end|panLang.Call(Some(None,None))f[dst;src;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memcpy")then price 38 96 n else None|_=>None end|_=>None end.
Lemma YaXJ {F} p n:YaXI p=Some n -> @Yb7 F YE p n.
Proof.
destruct p;try discriminate;destruct o as[[dst handler]|];try discriminate;destruct dst;try discriminate;destruct handler;try discriminate.
destruct l as[|a[|b[|c[|d rest]]]];try discriminate.
- destruct b;try discriminate;cbn[YaXI];destruct(bool_decide(m=strlit "memzero"))eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct(N.ltb_spec(w2n w+32) (dimword 64));try discriminate;intros[= <-]s r t k M;apply(YaXG s a(panLang.Const w) (w2n w)M);[cbn[eval];rewrite n2w_w2n;reflexivity|assumption].
- destruct c;try discriminate;cbn[YaXI];destruct(bool_decide(m=strlit "memcpy"))eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct(N.ltb_spec(w2n w+32) (dimword 64));try discriminate;intros[= <-]s r t k M;apply(YaXH s a b(panLang.Const w) (w2n w)M);[cbn[eval];rewrite n2w_w2n;reflexivity|assumption].
Qed.
Fixpoint scan_site_quote(callee:mlstring->option N) (p:prog 64) :option N:=match p with|Seq a b=>YiK 1(YnW(scan_site_quote callee a) (scan_site_quote callee b)) |If g a b=>YiK(YE p) (Yyj N.max(scan_site_quote callee a) (scan_site_quote callee b)) |Dec _ _ e q=>YiK(1+operand_steps e) (scan_site_quote callee q) |DecCall _ _ f _ q=>YiK(YE p) (YnW(callee f) (scan_site_quote callee q)) |_=>match YaXI p with Some n=>Some n|None=>Ydp callee p end end.
Theorem YaXK {F} callee: @Yds F callee ->forall p n,scan_site_quote callee p=Some n -> @Yb7 F YE p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn[scan_site_quote]in Q.
all:try solve[first[eapply(Yeg _ Env);exact Q|lazymatch type of Q with context[match YaXI ?p with _=>_ end] =>destruct(YaXI p)eqn:Lit;[injection Q as<-;apply YaXJ,Lit|eapply(Yeg _ Env);exact Q]end]].
- destruct(scan_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact(IH _ _ B(set_var m v st)o u h M).
- destruct(scan_site_quote callee p1)as[a|]eqn:A,(scan_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M;apply(YGr _ _ a b st M(fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct(scan_site_quote callee p1)as[a|]eqn:A,(scan_site_quote callee p2)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M E Nt W;rewrite YaR in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-YaR in W;lazymatch type of E with evaluate(?q,st)=_=>destruct(YaB YE q st)as[h H];rewrite H in W end;first[pose proof(IH _ _ A st r t h M E Nt H)|pose proof(IH _ _ B st r t h M E Nt H)];injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(scan_site_quote callee p)as[b|]eqn:B;try discriminate Q;injection Q as<-.
intros st r t k M;apply(YaKp _ _ _ _ _ a b st(fun _=>True)M).
+intros ps body ret ls L;split;[intros o u h;exact(Env _ _ _ _ _ L A(set_locals ls(dec_clock st))o u h M)|auto].
+intros u ls Mu _ o z h;exact(IH _ _ B(set_locals ls u)o z h Mu).
Qed.
End QvU.
Module QxU.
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
Import Qqo Qa6 Qmk.
Local Opaque evaluate.
Lemma YaXL {F} (s t:state 64 F)a p addr:eval s a=Some(ValWord addr) ->evaluate(Store a(panLang.Load One p),s)=(None,t) ->forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
cbn[eval]in E;destruct(eval s p)as[[[src]|fs|nm fs]|];try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _)in E;try discriminate E.
destruct(is_wf_shape(structs s)One)in E;try discriminate E;cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;try discriminate E.
injection E as<-;intros x diff;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QxU.
Module Qrl.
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
Import QT QU QaN Qa1 QN QbB Qbb QxU Qt7 QaZ Qaa QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaXM k:exp 64:=Op Add([Var Local(strlit "dst");Var Local(strlit "i")]++if k=?0 then[]else[Const(n2w k)]).
Lemma YaXN {F} (s:state 64 F)dst x k:Ya s(strlit "dst")dst ->Ya s(strlit "i") (n2w x) ->eval s(YaXM k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold YaXM;destruct(N.eqb_spec k 0)as[->|Nz];cbn[eval extra.OPT_MMAP app];rewrite D,X.
- change(Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Definition copy_store byte k src:prog 64:=if byte:bool then StoreByte(YaXM k)src else Store(YaXM k) (panLang.Load One src).
Inductive copy_block(d:N):prog 64->Prop:= |copy_advance:copy_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d))) |copy_write byte k src tail:k<d ->copy_block d tail ->copy_block d(Seq(copy_store byte k src)tail).
Lemma YaXO {F} d p:copy_block d p ->forall(s t:state 64 F)dst x size,Ya s(strlit "dst")dst ->Ya s(strlit "i") (n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 ->evaluate(p,s)=(None,t) ->YdV s t(w2n dst)size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct(YcZ _ _ _ _ E)as(? &_& ->);intros a R;reflexivity.
- destruct(Ya2 _ _ _ _ E)as(u&Put&Tail).
pose proof(YaXN s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yo by lia;lia).
assert(Post:locals u=locals s/\ YdV s u(w2n dst)size).
{ destruct byte;cbn[copy_store]in Put.
- destruct(YF5 _ _ _ _ _ _ _ A Inside Put)as(L&_&O);auto.
- split;[exact(proj1(Ybm _ _ _ _ Put))|intros a R].
apply(YaXL _ _ _ _ _ A Put);intros ->;lia. }
destruct Post as(L&O);assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite L;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite L;exact X).
intros a Range;rewrite(IHcopy_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_copy_block:=first[apply copy_advance|lazymatch goal with|-copy_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(copy_write _ true k) | |-copy_block _(Seq(StoreByte _ _)_)=>apply(copy_write _ true 0) | |-copy_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(copy_write _ false k) | |-copy_block _(Seq(Store _ _)_)=>apply(copy_write _ false 0)end;[lia|check_copy_block]].
Definition Y7z {F} (s:state 64 F)dst size:=exists x,x<=size/\ cursor s(strlit "i") (strlit "n")x size/\ Ya s(strlit "dst")dst.
Definition YaXP {F} dst size(p:prog 64):=forall s t:state 64 F,Y7z s dst size ->evaluate(p,s)=(None,t) ->Y7z t dst size/\ YdV s t(w2n dst)size.
Lemma YaXQ {F} dst size full d p:copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d -> (full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 -> @YaXP F dst size(While(chunk_guard(strlit "i") (strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t(x&Bound&Cur&D).
remember(size-x)as rem;revert x Heqrem s t Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Y1d _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as<-;split;[exists x;auto|intros a R;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Ya3c p(dec_clock s)Ordinary)as R;rewrite B in R;destruct r;contradiction||discriminate E. }
destruct Cur as[I Narg];pose proof(YaXO d p Shape(dec_clock s)u dst x size D I Go Cap B)as Mem.
pose proof(Yp1 _ _ _ Step(dec_clock s)_ I)as I';rewrite B in I';cbn[Yvy]in I';rewrite word_add_n2w in I'.
pose proof(Yp1 _ _ _ Out(dec_clock s)_ D)as D';rewrite B in D';cbn[Yvy]in D';rewrite(proj1 WORD_ADD_0)in D'.
pose proof(Yp1 _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B in N';cbn[Yvy]in N';rewrite(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(C&M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Definition YaXR {F} p:=forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma YaXS {F} g p:store_body p=true -> @YaXR F(While g p).
Proof.
intros Shape s t value;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- pose proof(Ya3c p(dec_clock s)Shape)as R;rewrite B in R;destruct r;contradiction||discriminate E.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Definition copy_prefix {F} dst size p:=@YaXR F p/\ @YaXP F dst size p.
Lemma YaXT {F} dst size p q:@copy_prefix F dst size p -> @copy_prefix F dst size q -> @copy_prefix F dst size(Seq p q).
Proof.
intros(Np&P) (Nq&Q);split.
- intros s t v E;destruct(YdA _ _ _ _ _ Np E)as(u&_&R);exact(Nq _ _ _ R).
- intros s t C E;destruct(Ya2 _ _ _ _ E)as(u&A&B).
destruct(P _ _ C A)as(Cu&O);destruct(Q _ _ Cu B)as(Ct&O');split;[exact Ct|intros a R;rewrite O',O by exact R;reflexivity].
Qed.
Lemma YaXU {F} dst size e p:@copy_prefix F dst size p -> @copy_prefix F dst size(If e p panLang.Skip).
Proof.
intros(N&P);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(N _ _ _ E)|rewrite evaluate_eqn in E;discriminate E].
- intros s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(P _ _ C E)|rewrite evaluate_eqn in E;injection E as<-;split;[exact C|intros a R;reflexivity]].
Qed.
Lemma YaXV {F} dst size p q:@copy_prefix F dst size p -> (forall(s t:state 64 F)v,Y7z s dst size ->evaluate(q,s)=(Some(panSem.Return v),t) ->YdV s t(w2n dst)size) ->forall(s t:state 64 F)v,Y7z s dst size ->evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->YdV s t(w2n dst)size.
Proof.
intros(N&P)Q s t v C E;destruct(YdA _ _ _ _ _ N E)as(u&A&B).
destruct(P _ _ C A)as(Cu&O);intros a R;rewrite(Q _ _ _ Cu B a R);exact(O a R).
Qed.
Lemma YX7 {F} (s t:state 64 F)dst size ret:Ya s(strlit "dst")dst ->Ya s(strlit "n") (n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->YdV s t(w2n dst)size.
Proof.
intros D Len Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Run& ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
assert(C:Y7z start dst size)by(exists 0;split;[lia|];unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(YdV start last(w2n dst)size).
eapply(YaXV dst size);[| |exact C|exact Run].
2:{ apply YaXV;[|apply YaXV;[|intros st en v _ R;rewrite(Yp5 _ _ _ R);intros a H;reflexivity]].
all:split;[apply YaXS;reflexivity|].
all:first[apply(YaXQ dst size true 8)|apply(YaXQ dst size false 1)]; [check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room]. }
apply YaXU,YaXT.
all:split;[apply YaXS;reflexivity|].
all:first[apply(YaXQ dst size true 32)|apply(YaXQ dst size true 8)]; [check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qrl.
Module Qc5.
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
Import QT QN QU QaZ QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qam QaI QaN Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Definition YaXW:=match YaMg with DecCall _ _ _ _(Seq _ stores)=>stores|_=>panLang.Skip end.
Definition Yjk {F} (s:state 64 F)rec parent previous kind msg:=memory s rec=panSem.Word parent/\ Yl s rec 8=panSem.Word previous/\ Yl s rec 16=panSem.Word kind/\ Yl s rec 40=panSem.Word msg.
Definition record_store offset(e:exp 64) :=Store(QU.increment(strlit "rec") (n2w offset))e.
Lemma YaXX {F} offset e tail(s t:state 64 F)ret rec w:Ya s(strlit "rec")rec ->eval s e=Some(ValWord w) ->evaluate(Seq(record_store offset e)tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\ globals u=globals s/\ Yl u rec offset=panSem.Word w/\ (forall x,x<>(rec+n2w offset)%w ->memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Rec V E;destruct(YcV _ _ _ _ _ _ E)as(u&W&Run).
destruct(YbQ _ _ _ _ _ _(QU.Ybg s _ _(n2w offset)Rec)V W)as(_&Stored&Other).
destruct(Ybm _ _ _ _ W)as(L&G);exists u;auto.
Qed.
Lemma YaXY {F} name key tail(s t:state 64 F)w ret:Ya s key w ->evaluate(Seq(Assign Global name(Var Local key))tail,s)=(Some(panSem.Return ret),t) ->evaluate(tail,set_global name(ValWord w)s)=(Some(panSem.Return ret),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite K in E;destruct(is_valid_value _ _ _ _)in E;[exact E|discriminate E].
Qed.
Theorem YaXZ {F} (s t:state 64 F)rec parent previous child kind msg ret:Ya s(strlit "rec")rec ->Ya s(strlit "parent")parent ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord previous) ->Ya s(strlit "child")child ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaXW,s)=(Some(panSem.Return ret),t) ->ret=ValWord child/\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ Yjk t rec parent previous kind msg.
Proof.
intros Rec P Prev Child K M E.
destruct(YaXX 0(Var Local(strlit "parent"))_ s t ret rec parent Rec P E)as(u&L0&G0&W0&O0&E1).
assert(Ru:Ya u(strlit "rec")rec)by(unfold Ya;rewrite L0;exact Rec).
assert(PrevU:eval u(Var Global(strlit "cur_cont"))=Some(ValWord previous))by(change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct(YaXX 8 _ _ u t ret rec previous Ru PrevU E1)as(v&L1&G1&W1&O1&E2).
assert(Rv:Ya v(strlit "rec")rec)by(unfold Ya;rewrite L1;exact Ru).
assert(Kv:eval v(Var Local(strlit "kind"))=Some(ValWord kind))by(unfold Ya in K;cbn[eval];rewrite L1,L0;exact K).
destruct(YaXX 16 _ _ v t ret rec kind Rv Kv E2)as(z&L2&G2&W2&O2&E3).
assert(Rz:Ya z(strlit "rec")rec)by(unfold Ya;rewrite L2;exact Rv).
assert(Mz:eval z(Var Local(strlit "msg"))=Some(ValWord msg))by(cbn[eval];rewrite L2,L1,L0;exact M).
destruct(YaXX 40 _ _ z t ret rec msg Rz Mz E3)as(a&L3&G3&W3&O3&E4).
assert(Ca:Ya a(strlit "child")child)by(unfold Ya;rewrite L3,L2,L1,L0;exact Child).
assert(Ra:Ya a(strlit "rec")rec)by(unfold Ya;rewrite L3;exact Rz).
apply(YaXY _ _ _ _ _ _ _ Ca)in E4;apply(YaXY _ _ _(set_global(strlit "ev") (ValWord child)a)_ _ _ Ra)in E4.
rewrite evaluate_eqn in E4;cbn[evaluate_body eval set_global set_globals locals]in E4;rewrite Ca in E4.
destruct(_<=?_)in E4;[injection E4 as<- <-|discriminate E4].
split;[reflexivity|];cbn[empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
change(Yjk a rec parent previous kind msg);unfold Yjk,Yl in*.
rewrite<-(proj1 WORD_ADD_0 rec)at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.
Definition Yq6 {F} (s:state 64 F) :=exists prev,FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord prev).
Lemma YaXa {F} p(s t:state 64 F)r:Yq6 s ->evaluate(p,s)=(r,t) ->Yq6 t.
Proof.
intros(prev&P)E;destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj E P))as([[w]|fs|name fs] &G&Sh);try discriminate Sh;exists w;exact G.
Qed.
Lemma YaXb {F} (s t:state 64 F)key f args tail ret:Yq6 s ->evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->exists w(entry last:state 64 F),locals entry=locals s|+ (key,ValWord w) /\ Yq6 entry/\ evaluate(tail,entry)=(Some(panSem.Return ret),last) /\ memory t=memory last/\ globals t=globals last.
Proof.
intros Cont E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];try discriminate E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|];try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]u]eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct(_&&_)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as[OneVal _];apply bool_decide_spec in OneVal.
destruct v as[[w]|fs|name fs];try discriminate OneVal.
destruct(evaluate(tail,_))as[o last]eqn:Tail;injection E as -> <-.
exists w,(set_var key(ValWord w) (set_locals(locals s)u)),last.
split;[reflexivity|];split;[change(Yq6 u);eapply YaXa;[|exact Call];exact Cont|auto].
Qed.
Theorem YaXc {F} (s t:state 64 F)parent kind msg ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq6 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec previous,ret=ValWord child/\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ Yjk t rec parent previous kind msg.
Proof.
intros Ev Cont K M E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&Parent&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Parent;rewrite Ev in Parent;injection Parent as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaXb start z _ _ _ _ _ Cont Body)as(child&u&v&Lu&Cu&Call&Mv&Gv).
destruct(YaXb _ _ _ _ _ _ _ Cu Call)as(rec&a&b&La&Ca&Clear&Mb&Gb).
rewrite evaluate_eqn in Clear;cbn[evaluate_body]in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context[evaluate(?p,a)]=>destruct(evaluate(p,a))as[[r|]d]eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact(Ynh p eq_refl _ _ _ Zero)end. }
destruct(YyI _ _ _ _ Zero)as(Ld&_).
destruct(YaXa _ _ _ _ Ca Zero)as(prev&Current).
assert(D:forall key,FLOOKUP(locals d)key=FLOOKUP(((locals start|+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec)))key)by(intro key;rewrite Ld,La,Lu;reflexivity).
destruct(YaXZ d b rec parent prev child kind msg ret)as(-> &EvB&RecB&Link);try exact Current;try exact Clear;try solve[unfold Ya;rewrite D;unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[reflexivity|exact K|exact M]].
exists child,rec,prev;split;[reflexivity|];cbn[set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold Yjk,Yl in*;cbn[set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End Qc5.
Module QsL.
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
Import Qqo Qa1 Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc5.
Fixpoint drop_declarations(n:nat) (p:prog 64) :=match n,p with S k,Dec _ _ _ q=>drop_declarations k q|_,_=>p end.
Definition Yeo:=match drop_declarations 11(Yh guestFn_finish_child)with|Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YaXd i:=panLang.Load One(QU.increment(strlit "rec") (n2w i)).
Lemma YFJ {F} (s:state 64 F)rec i w v:Ya s(strlit "rec")rec ->Yl s rec i=panSem.Word w ->eval s(YaXd i)=Some v ->v=ValWord w.
Proof.
intros R M E;unfold YaXd in E;cbn[eval]in E;rewrite(QU.Ybg s _ _ _ R)in E.
cbn[ValWord mem_load mem_load_f is_wf_shape]in E;destruct(classical_dec _)in E;try discriminate E.
unfold Yl in M;rewrite M in E;injection E as<-;reflexivity.
Qed.
Lemma YaXe {F} key sh e q(s t:state 64 F)v:evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\ evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\ memory t=memory u.
Proof. intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B& ->);exists x,u;auto. Qed.
Theorem YaXf {F} (s t:state 64 F)child rec parent previous kind msg ret:FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yjk s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\ Ya u(strlit "msg")msg/\ memory u=memory s/\ evaluate(Yeo,u)=(Some(panSem.Return ret),last) /\ memory last=memory t/\ code u=code s/\ memaddrs u=memaddrs s/\ (forall flag,Yl s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
destruct(YaXe _ _ _ _ _ _ _ E)as(r&z&R&Body&M0);change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YaXe _ _ _ _ _ _ _ Body)as(c&z' &C&Body' &M1);change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YaXe _ _ _ _ _ _ _ E)as(val&z&V&T&Mem);lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YFJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0. restore_binding rec Body' 16 Kind. restore_binding rec Body' 40 Msg.
destruct(YaXe _ _ _ _ _ _ _ Body')as(refund&rz&ReadRefund&RefundBody&RM).
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YFJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YaXe _ _ _ _ _ _ _ Body')as(val&z&_&T&Mem);clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body';cbn[evaluate_body]in Body'.
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
rewrite Skip in Body';change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body';cbn iota in Body';rewrite(evaluate_eqn panLang.Skip)in Body'.
apply(YaXY _ _ _ entry _ _ _ P)in Body'.
set(pstate:=set_global(strlit "ev") (ValWord parent)entry)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YFJ pstate rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>exists st,last end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold pstate,entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QsL.
Module Qc2.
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
Import Qqo Qam Qa6 Qmk.
Local Opaque evaluate.
Import QiF.
Import QZ.
Lemma Ye4 {F} (s:state 64 F)ev offset w:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->memaddrs s(ev+n2w offset)%w ->Yl s ev offset=panSem.Word w ->eval s(YgZ offset)=Some(ValWord w).
Proof.
intros G D M;unfold Yl in M;unfold YgZ,Ybb;cbn[eval];rewrite(YdJ s _ _ _ G).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
End Qc2.
Module Qil.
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
Import Qqo Qa6 Qmk.
Local Opaque evaluate.
Import Qta.
Import QZ Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import QsL QaR QbZ.
Definition Ye3(i:N):exp 64:=panLang.Load One(QU.increment(strlit "t") (n2w i)).
Definition YU1:=match Yh guestFn_htab_truncate with|Dec _ _ _(Seq loop _) =>loop|_=>panLang.Skip end.
Definition YO9:=Cmp Lower(Var Local(strlit "n")) (Ye3 24).
Definition truncate_body:=match YU1 with While _ b=>b|_=>panLang.Skip end.
Lemma YaXg {F} (s:state 64 F)tab current:Ya s(strlit "t")tab ->memaddrs s(tab+n2w 24)%w ->Yl s tab 24=panSem.Word current ->eval s(Ye3 24)=Some(ValWord current).
Proof.
intros T D M;unfold Yl in M;unfold Ye3;cbn[eval];rewrite(Ybg _ _ _ _ T).
cbn[mem_load mem_load_f ValWord is_wf_shape];destruct(classical_dec _);[rewrite M;reflexivity|contradiction].
Qed.
Definition YWp(YaXh count_field:N):prog 64:=Call(Some(None,None)) (strlit "htab_truncate") [YlD YaXh;YlD count_field].
Definition YSb {F} (s:state 64 F)child ti ni:=exists tab saved current,Yl s child ti=panSem.Word tab/\ Yl s child ni=panSem.Word saved/\ Yl s tab 24=panSem.Word current/\ memaddrs s(tab+n2w 24)%w/\ w2n current<=w2n saved.
Lemma YaXi {F} (s t:state 64 F)child ti ni:memory t=memory s ->memaddrs t=memaddrs s ->YSb s child ti ni ->YSb t child ti ni.
Proof. intros M D;unfold YSb,Yl;rewrite M,D;auto. Qed.
End Qil.
Module Qsz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qet QaB QT QN QU Qao Qab Qa1 Qax QeI Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YaXj {F} p:=@Ya8e F _(fun s=>s)p.
Lemma YaXk {F} key sh e p: @YaXj F p -> @YaXj F(Dec key sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try(injection E as<- <-;reflexivity).
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(P(set_var key v s)u o C B).
Qed.
Lemma YaXl {F} p q: @YaXj F p -> @YaXj F q -> @YaXj F(Seq p q).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[out|]u]eqn:P;[injection E as<- <-;exact(A _ _ _ C P)|].
exact(eq_trans(B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ P)C)E) (A _ _ _ C P)).
Qed.
Lemma YaXm {F} e p q: @YaXj F p -> @YaXj F q -> @YaXj F(If e p q).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]|xs|nm xs]|];try(injection E as<- <-;reflexivity).
destruct(negb _)in E;[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma YaXn {F}:@YaXj F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as<- <-;reflexivity. Qed.
Lemma YGh {F} p:Ymw(fun _=>false)p=true -> @YaXj F p.
Proof. intro Q;exact(@YCb F(state 64 F) (fun s=>s) (fun _=>false) (fun _ bad=>False_rect _(Bool.diff_false_true bad))p Q). Qed.
Lemma YzD {F}:@YaXj F(Yh guestFn_htab_find_leaf).
Proof. apply YaXk,YaXk,YaXk,YaXl;[|apply YGh;reflexivity].
refine(@Ya8h F(state 64 F) (fun s=>s)_ _ _);apply YaXk,YaXl;[apply YaXm;[apply YaXn|]|];apply YGh;reflexivity. Qed.
Lemma YZx {F}:@YaXj F(Yh guestFn_memeq).
Proof. apply YGh;reflexivity. Qed.
Fixpoint one_return(q:prog 64):bool:=match q with|Seq a b|If _ a b=>one_return a&&one_return b|Dec _ _ _ b=>one_return b|Store _ _|Assign Local _ _|panLang.Skip=>true|panLang.Return(panLang.Const w)=>bool_decide(w=n2w 1) |_=>false end.
Lemma YaXo {F} p:one_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 1).
Proof.
induction p;intros Q s' t' rv E;cbn[one_return]in Q;try discriminate Q;try solve[exfalso;exact(Ynh _ eq_refl _ _ _ E)].
- rewrite evaluate_eqn in E;discriminate E.
- destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&V&Run&_);eapply IHp;eassumption.
- destruct v;try discriminate Q;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- exfalso;exact(Ynh(Store e e0)eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s'))as[[out|]u]eqn:Run;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s' e)as[[[w]|xs|nm xs]|];try discriminate E;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct e;try discriminate Q;apply bool_decide_spec in Q;subst;apply YuE in E;injection E as<-;reflexivity.
Qed.
Definition YaXp {F} (p:prog 64):=forall(s t:state 64 F)v,code s=Yi ->evaluate(p,s)=(Some(panSem.Return v),t) ->v<>ValWord(n2w 1) ->Yj t=Yj s.
Lemma YaXq {F} k sh e p: @YaXp F p -> @YaXp F(Dec k sh e p).
Proof.
intros P s t v C E Miss;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&Run& ->).
exact(P(set_var k x s)u v C Run Miss).
Qed.
Lemma YaXr {F} key sh f args tail params body rt:FLOOKUP Yi f=Some(params,(body,rt)) -> @YaXj F body -> @YaXp F tail -> @YaXp F(DecCall key sh f args tail).
Proof.
intros D Pure P s t v C E Miss.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&shape&rv&u&last&_&L&B&Tail& ->).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
exact(eq_trans(P entry last v(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Tail Miss) (Pure(set_locals _(dec_clock s))u _ C B)).
Qed.
Lemma YaXs {F} p q:@YaXj F p -> @YaXp F q -> @YaXp F(Seq p q).
Proof.
intros Pure Q s t v C E Miss;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(Pure _ _ _ C B)|].
exact(eq_trans(Q u t v(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E Miss) (Pure s u _ C B)).
Qed.
Theorem YaXt {F}:@YaXp F(Yh guestFn_htab_del).
Proof.
apply YaXq,YaXq.
eapply YaXr;[|apply YzD|];[vm_compute;reflexivity|].
apply YaXs;[apply YGh;reflexivity|apply YaXq].
eapply YaXr;[|apply YZx|];[vm_compute;reflexivity|].
apply YaXs;[apply YGh;reflexivity|].
intros s t v C E Miss;exfalso;apply Miss;eapply YaXo;[|exact E];vm_compute;reflexivity.
Qed.
Lemma YaXu {F} key v(s u:state 64 F):locals u=locals(set_var key v s) ->locals(YcU s u key)=locals s.
Proof.
intro Eq;unfold YcU;cbn[locals set_locals];rewrite Eq;apply fmap_eq_flookup;intro k.
rewrite FLOOKUP_pan_res_var_thm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
repeat destruct(decide _);congruence.
Qed.
Lemma YaXv {F} (s t:state 64 F):locals t=locals s ->Yj t=Yj s ->t=set_clock(clock t)s.
Proof. destruct s,t;cbn[panSem.locals panSem.clock Yj set_locals set_clock];intros L H;injection H;intros;subst;reflexivity. Qed.
Definition YaXw {F} (s t:state 64 F)rv:=exists(args:list(panSem.v 64))ls sh(entry last:state 64 F),lookup_code(code s) (strlit "htab_del")args=Some(Yh guestFn_htab_del,(ls,sh)) /\ Yj entry=Yj s/\ locals entry=ls/\ evaluate(Yh guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\ (forall tab,Ya s(strlit "t")tab ->Ya entry(strlit "t")tab).
Lemma YaXx {F} (s t:state 64 F):code s=Yi ->evaluate(truncate_body,s)=(None,t) ->locals t=locals s/\ exists rv,YaXw s t rv/\ (rv<>ValWord(n2w 1) ->t=set_clock(clock t)s).
Proof.
intros C E;destruct(YdW _ _ _ _ _ _ E)as(pos&u&_&Tail& ->).
destruct(YdW _ _ _ _ _ _ Tail)as(leaf&z&_&Call& ->).
lazymatch type of Call with evaluate(_,?q)=_=>set(arg_state:=q)in*end.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A in Call;try discriminate Call.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in Call;try discriminate Call.
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
assert(Code:code arg_state=Yi)by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(clock arg_state=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(?p,?st)]=>set(entry:=st)in*;destruct(evaluate(p,entry))as[[r|]last]eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct(negb _)in Call;try discriminate Call;injection Call as<-.
lazymatch goal with|- locals ?t=locals s/\ _=>set(finish:=t)end.
assert(Loc:locals finish=locals s).
{ unfold finish;apply YaXu with(v:=pos);apply YaXu with(v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn[extra.OPT_MMAP]in A.
assert(Ta:FLOOKUP(locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change(FLOOKUP(locals arg_state) (strlit "t"))with(eval arg_state(Var Local(strlit "t")))in Ta.
rewrite Ta in A;cbn[option.OPTION_BIND Basics.compose]in A.
lazymatch type of A with context[eval arg_state ?k]=>destruct(eval arg_state k)eqn:Key in A end;[|discriminate A].
cbn[option.OPTION_BIND Basics.compose]in A;injection A as<-;reflexivity.
- intro Miss;apply YaXv;[exact Loc|exact(YaXt entry last v C B Miss)].
Qed.
Theorem YaXy {F} (s u t:state 64 F)r:code s=Yi ->QaR.Yan YO9 s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YU1,s)=(r,t) ->r<>Some TimeOut ->YaXw(dec_clock s)u(ValWord(n2w 1)).
Proof.
intros C Guard Body Run Good;destruct(YaXx(dec_clock s)u C Body)as(_&val&Site&Failed).
destruct(decide(val=ValWord(n2w 1)))as[->|Miss];[exact Site|].
specialize(Failed Miss);exfalso;apply Good.
unfold QaR.Yan in Guard;destruct(eval s YO9)as[[[w]|fs|name fs]|]eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as[Take Clock];apply Bool.negb_true_iff in Clock.
assert(Next:evaluate(YU1,u)=(r,t)).
{ change(evaluate(While YO9 truncate_body,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G,Take,Clock,fix_clock_evaluate,Body in Run;exact Run. }
assert(Sm:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Body)as B;cbn[dec_clock set_clock clock]in B;apply N.eqb_neq in Clock;lia. }
assert(U:u=set_clock(clock u)s)by(rewrite Failed at 1;destruct s;reflexivity).
apply(Ya4S YU1 s(clock u)r t Sm Run);rewrite<-U;exact Next.
Qed.
End Qsz.
Module QVE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Definition YaXz:=site[nested;nested;nested;right_seq;nested;nested;right_seq;nested;nested] (Yh guestFn_htab_del).
Definition Y5p:=match YaXz with Dec _ _ _(Seq shuffle _) =>shuffle|_=>panLang.Skip end.
Definition YaY0:=match YaXz with Dec _ _ _(Seq _(Seq _ tail)) =>tail|_=>panLang.Skip end.
Definition YaY1:exp 64:=Op Sub[Ye3 24;panLang.Const(n2w 1)].
Lemma YaY2:YaXz=Dec(strlit "count")One YaY1(Seq Y5p(Seq(panLang.Store(increment(strlit "t") (n2w 24)) (Var Local(strlit "count")))YaY0)).
Proof. reflexivity. Qed.
Lemma YaY3 {F} (s t:state 64 F):Yj t=Yj s ->memory t=memory s.
Proof. intro H;exact(f_equal(@memory 64 F)H). Qed.
End QVE.
Module QV8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qax.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ QaI QcG.
Import asm.
Import QVE QxU QaN Qmk.
Definition YaY4:=match YaY0 with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition YaY5:=match YaY0 with Seq _(Seq(panLang.Store a _)_) =>a|_=>panLang.Const(n2w 0)end.
Definition YaY6:=match YaY0 with Seq(If _ _ no)_=>no|_=>panLang.Skip end.
Definition YaY7:=match YaY0 with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma YaY8 {F} (s t:state 64 F)tab leaf slot value:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->eval s YaY5=Some(ValWord slot) ->evaluate(YaY7,s)=(Some(panSem.Return value),t) ->forall x,x<>slot ->x<>(tab+n2w 72)%w ->memory t x=memory s x.
Proof.
intros T L A E x D H.
destruct(YcV _ _ _ _ _ _ E)as(u&Copy&Tail).
destruct(Ybm _ _ _ _ Copy)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf))by(cbn[eval];rewrite Lu;exact L).
destruct(YaAL _ _ _ _ _ _ _ _(Ybg u _ _(n2w 72)Tu)Le Tail)as(z&_&_&Other&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Z;subst t|discriminate End].
change(memory z x=memory s x);rewrite Other by exact H;eapply YaXL;[exact A|exact Copy|exact D].
Qed.
Theorem YaY9 {F} (s t:state 64 F)tab leaf slot test value:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->eval s YaY5=Some(ValWord slot) -> (tab+n2w 24)%w<>slot ->eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->evaluate(YaY0,s)=(Some(panSem.Return value),t) ->Yl t tab 24=Yl s tab 24.
Proof.
intros T L A D G Yes E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return value),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(YiD(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybm _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Au:eval u YaY5=Some(ValWord slot))by(unfold YaY5 in*;change(eval u(Op Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn[eval extra.OPT_MMAP]in*;rewrite Lu;exact A).
unfold Yl;rewrite(YaY8 _ _ _ _ _ _ Tu Le Au E _ D)by frame_offsets.
destruct(YbQ _ _ _ _ _ _(Ybg s _ _(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=_)Put)as(_&_&Other);apply Other;frame_offsets.
Qed.
End QV8.
Module Qe2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk.
Definition YIE key off:exp 64:=Op Add[Var Local(strlit "nodes");Panop Mul[Var Local key;panLang.Const(n2w 32)];panLang.Const off].
Definition Yb1(nodes i off:word 64) := (nodes+(i*n2w 32+off))%w.
Lemma YDC {F} (s:state 64 F)key nodes i off:Ya s(strlit "nodes")nodes ->Ya s key i ->eval s(YIE key off)=Some(ValWord(Yb1 nodes i off)).
Proof.
intros B I;unfold YIE;cbn[eval extra.OPT_MMAP];rewrite B,I.
change(Some(ValWord(nodes+(i*n2w 32+(off+n2w 0)))%w)=Some(ValWord(Yb1 nodes i off)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Ywe(tab nodes:word 64)cap:=w2n tab+88<=dimword 64/\ w2n nodes+(cap+1)*32<=dimword 64/\ (w2n tab+88<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n tab).
Lemma Ysb nodes i off cap:w2n(nodes:word 64)+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n off<32 ->w2n(Yb1 nodes i off)=w2n nodes+w2n i*32+w2n off.
Proof.
intros Room I O;unfold Yb1,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 32:word 64))with 32.
change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;apply N.add_assoc.
Qed.
Lemma YaYA tab nodes cap i off:Ywe tab nodes cap ->w2n i<=cap ->w2n off<32 -> (tab+n2w 24)%w<>Yb1 nodes i off.
Proof.
intros(T&N&D)I O Eq;apply(f_equal w2n)in Eq;rewrite(Ysb _ _ _ _ N I O)in Eq.
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 24:word 64))with 24 in Eq;change(dimword 64)with 18446744073709551616 in*;rewrite N.mod_small in Eq by lia;lia.
Qed.
End Qe2.
Module QKD.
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
Import Qe7.
Open Scope N_scope.
Import Ast.
Import string.
Import panProps.
Import QT QN Qt1.
Import QBV.
Local Opaque Yi guestAst.
Import Qa02.
Import SourceSemantics.
Import HostMemory.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yqd Ya1W.
Import QeI Qap QaR QB3.
Import Qa07 Qah.
Import Parameters.
Import Q7x Qbt QbQ.
Import pan_globalsProof.
Definition YaYB {F} key(s:state 64 F)r t:=clock t=clock s/\ (Ykp r=true ->exists addr,memaddrs s addr/\ t=set_var key(panSem.Val(memory s addr))s).
Lemma YaYC {F} key a(s t:state 64 F)r:evaluate(Assign Local key(panLang.Load One a),s)=(r,t) ->YaYB key s r t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval].
destruct(eval s a)as[[[addr]|fs|nm fs]|];try solve[intros[= <- <-];split;[reflexivity|discriminate]].
cbn[ValWord mem_load mem_load_f];destruct(is_wf_shape _ _)in*;try solve[intros[= <- <-];split;[reflexivity|discriminate]].
destruct(classical_dec _)as[D|];try solve[intros[= <- <-];split;[reflexivity|discriminate]].
destruct(is_valid_value _ _ _ _);intros[= <- <-];split;try reflexivity;try discriminate;intros _;exists addr;auto.
Qed.
Lemma YaYD {F} key g l h(s t:state 64 F)r:evaluate(If g(Assign Local key(panLang.Load One l)) (Assign Local key(panLang.Load One h)),s)=(r,t) ->YaYB key s r t.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|fs|nm fs]|];try solve[intros[= <- <-];split;[reflexivity|discriminate]].
destruct(negb _);apply YaYC.
Qed.
Lemma YaYE {F} (s:state 64 F)r t:evaluate(leaf_body,s)=(r,t) ->YaYB(strlit "n")s r t.
Proof.
unfold leaf_body,Yh,guestFn_htab_find_leaf;cbn[panLang.body].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|- context[match eval s ?e with _=>_ end] =>destruct(eval s e)as[v|]end; [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
destruct(bool_decide _); [|intros E;injection E as<- <-;split; [reflexivity|discriminate]].
match goal with|- context[evaluate(Seq ?first ?second,?st)] =>set(inner:=st);destruct(evaluate(Seq first second,inner))as[o u]eqn:S end.
intros E;injection E as<- <-. rewrite evaluate_eqn in S;cbn[evaluate_body]in S;rewrite fix_clock_evaluate in S.
match type of S with context[evaluate(If ?g panLang.Break panLang.Skip,inner)] =>rewrite(evaluate_eqn(If g panLang.Break panLang.Skip))in S;cbn[evaluate_body]in S;destruct(eval inner g)as[[[w]|xs|nm xs]|]end;try solve[injection S as<- <-;split; [reflexivity|discriminate]].
destruct(negb _).
- rewrite evaluate_eqn in S;cbn[evaluate_body]in S;injection S as<- <-;split; [reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in S;cbn[evaluate_body]in S.
apply YaYD in S. destruct S as[C U];split; [exact C|]. intro repeat.
destruct(U repeat)as(addr&D& ->). exists addr;split;[exact D|apply Ya5g;discriminate].
Qed.
Lemma YaYF {F} (s:state 64 F)r t:evaluate(YBI,s)=(r,t) ->clock s<=1+clock t \/exists addr,memaddrs s addr/\ 0<clock s/\ evaluate(YBI,set_var(strlit "n") (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[YBI evaluate_body]in E.
destruct(eval s(YCX(strlit "n")))as[[[w]|fs|nm fs]|]eqn:G;try(injection E as<- <-;left;lia).
destruct(negb _)in E;[|injection E as<- <-;left;lia].
destruct(clock s=?0)eqn:C in E;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:B in E.
destruct(YaYE _ _ _ B)as(Cl&Next);cbn[clock dec_clock set_clock]in Cl.
destruct(Ykp res)eqn:Again.
- destruct(Next eq_refl)as(addr&Dom& ->);right;exists addr;split;[exact Dom|split;[lia|]].
destruct res as[res|];[destruct res|];try discriminate Again;exact E.
- destruct res as[res|];[destruct res|];try discriminate Again;injection E as<- <-;left;lia.
Qed.
Definition YCz:N:=3888119741.
Definition YaYG i:word 64:=(n2w sourceBase+n2w i*n2w 8)%w.
Lemma YaYH addr:ordinaryDomain addr ->exists i,i<YCz/\ addr=YaYG i.
Proof. unfold ordinaryDomain;intro D;apply pan_globalsProof.in_addresses in D as(i&Eq&Bound);exists i;split;assumption. Qed.
Definition YaYI {F} (s:state 64 F)i:=if i=?0 then s else set_var(strlit "n") (panSem.Val(memory s(YaYG(i-1))))s.
Theorem YaYJ {F}:@YtV F YBI(2+YCz).
Proof.
intros s r t M Run Good.
assert(Advance:forall i k o u,i<1+YCz ->evaluate(YBI,set_clock k(YaYI s i))=(o,u) ->o<>Some TimeOut ->k<=1+clock u \/exists j,j<1+YCz/\ 0<k/\ evaluate(YBI,set_clock(k-1) (YaYI s j))=(o,u)).
{ intros i k o u _ E _;destruct(YaYF _ _ _ E)as[Stop|(addr&In&Pos&Next)];[left;exact Stop|].
assert(D:ordinaryDomain addr).
{ change(memaddrs(YaYI s i)addr)in In;unfold YaYI in In;destruct(i=?0);change(memaddrs s addr)in In;rewrite(proj2 M)in In;exact In. }
destruct(YaYH _ D)as(j&Small& ->);right;exists(1+j);split;[lia|split;[exact Pos|]].
unfold YaYI in*;replace(1+j=?0)with false by(symmetry;apply N.eqb_neq;lia).
replace(1+j-1)with j by lia;destruct(i=?0);[exact Next|].
unfold set_var in Next;cbn[dec_clock set_clock clock set_locals locals memory]in Next;rewrite FUPDATE_EQ in Next;exact Next. }
eapply(Ya4m YBI(YaYI s) (1+YCz)Advance(clock s)0);[unfold YCz;lia| |exact Good].
change(evaluate(YBI,set_clock(clock s)s)=(r,t));replace(set_clock(clock s)s)with s by(destruct s;reflexivity);exact Run.
Qed.
Theorem YaYK {F}:@YtV F(Yh guestFn_htab_find_leaf) (2+YCz).
Proof.
apply Ya4f,Ya4f,Ya4f;replace(2+YCz)with((2+YCz)+0)by lia.
apply Ya4e;[apply YaYJ|]. apply Ya4R,Ya4n,Ya2w;reflexivity.
Qed.
Import Qbf Qil.
Definition leaf_price:=YaJv(Yh guestFn_htab_find_leaf) (2+YCz).
Definition leaf_lookup f:=if bool_decide(f=strlit "htab_find_leaf")then leaf_price else YaJx f.
Lemma YaYL {F}:@Yds F leaf_lookup.
Proof.
intros f args p sh n D Q;unfold leaf_lookup in Q;destruct(bool_decide _)eqn:Leaf.
- apply bool_decide_spec in Leaf;subst f.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact(YaJw _ _ _ Q YaYK).
- exact(YaJy _ _ _ _ _ D Q).
Qed.
Definition YaYM:=Ydp leaf_lookup(Yh guestFn_htab_del).
Definition YaYN f:=if bool_decide(f=strlit "htab_del")then YaYM else leaf_lookup f.
Lemma YaYO {F}:@Yds F YaYN.
Proof.
intros f args p sh n D Q;unfold YaYN in Q;destruct(bool_decide _)eqn:Del.
- apply bool_decide_spec in Del;subst f.
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact(Yeg _ YaYL _ _ Q).
- exact(YaYL _ _ _ _ _ D Q).
Qed.
Definition YaYP:=Ydp YaYN truncate_body.
Example checked_access_prices: (leaf_price,YaYM,YaYP)=(Some 167189148973,Some 5268402250293,Some 5268402250320).
Proof. vm_compute;reflexivity. Qed.
Theorem YaYQ {F}:@Yb7 F YE truncate_body 5268402250320.
Proof. exact(Yeg _ YaYO _ _(f_equal snd checked_access_prices)). Qed.
End QKD.
Module Qbe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QV8 Qe2.
Definition YaYR:=match YaY6 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition YaYS:=match YaY6 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YfQ {F} (s:state 64 F)nodes i off w:=memory s(Yb1 nodes i(n2w off))=panSem.Word w.
Lemma YaYT {F} (s:state 64 F)key nodes i off w v:Ya s(strlit "nodes")nodes ->Ya s key i ->YfQ s nodes i off w ->eval s(panLang.Load One(YIE key(n2w off)))=Some v ->v=ValWord w.
Proof.
intros B I M E;cbn[eval]in E;rewrite(YDC _ _ _ _ _ B I)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;[unfold YfQ in M;rewrite M in E;now injection E|discriminate E].
Qed.
Lemma YaT {F} (s:state 64 F)k w:Ya(set_var k(ValWord w)s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma Yat {F} (s:state 64 F)k v j w:k<>j ->Ya s j w ->Ya(set_var k v s)j w.
Proof. intros D H;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact H. Qed.
Definition YaYU {F} (s:state 64 F)p g left:=set_var(strlit "s") (ValWord left) (set_var(strlit "g") (ValWord g) (set_var(strlit "p") (ValWord p)s)).
Lemma YaYV {F} (s t:state 64 F)nodes leaf p g left:Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->YfQ s nodes leaf 0 p ->YfQ s nodes p 0 g ->YfQ s nodes p 8 left ->evaluate(YaY6,s)=(None,t) ->exists u,evaluate(Seq YaYS YaYR,YaYU s p g left)=(None,u) /\ memory u=memory t.
Proof.
intros B L P G S E;destruct(YdW _ _ _ _ _ _ E)as(vp&a&Vp&Ea& ->).
pose proof(YaYT _ _ _ _ _ _ _ B L P Vp)as ->.
set(one:=set_var(strlit "p") (ValWord p)s)in*.
assert(B1:Ya one(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(P1:Ya one(strlit "p")p)by apply YaT.
destruct(YdW _ _ _ _ _ _ Ea)as(vg&b&Vg&Eb& ->).
pose proof(YaYT one _ _ _ 0 g _ B1 P1 G Vg)as ->.
set(two:=set_var(strlit "g") (ValWord g)one)in*.
assert(B2:Ya two(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B1]).
assert(P2:Ya two(strlit "p")p)by(apply Yat;[discriminate|exact P1]).
destruct(YdW _ _ _ _ _ _ Eb)as(vl&c&Vl&Ec& ->).
pose proof(YaYT two _ _ _ 8 left _ B2 P2 S Vl)as ->.
exists c;split;[exact Ec|reflexivity].
Qed.
Theorem YaYW {F} (s t:state 64 F)nodes p leaf left right:Ya s(strlit "nodes")nodes ->Ya s(strlit "p")p ->Ya s(strlit "leaf")leaf ->Ya s(strlit "s")left ->YfQ s nodes p 16 right ->evaluate(YaYS,s)=(None,t) ->t=if bool_decide(left=leaf)then set_var(strlit "s") (ValWord right)s else s.
Proof.
intros B P L S M E.
change(evaluate(If(Cmp Equal(Var Local(strlit "s")) (Var Local(strlit "leaf"))) (Assign Local(strlit "s") (panLang.Load One(YIE(strlit "p") (n2w 16))))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite S,L in E.
cbn[ValWord word_cmp]in E;destruct(bool_decide(left=leaf))eqn:D.
- change(evaluate(Assign Local(strlit "s") (panLang.Load One(YIE(strlit "p") (n2w 16))),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(panLang.Load One(YIE(strlit "p") (n2w 16))))as[v|]eqn:R;try discriminate E.
pose proof(YaYT _ _ _ _ _ _ _ B P M R)as ->.
destruct(is_valid_value _ _ _ _)in E;[now injection E|discriminate E].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;now injection E.
Qed.
End Qbe.
Module Qh3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 Q7x Qbe Qbt Qap QaR.
Lemma YaYX {F} key a(s t:state 64 F)v r:eval s(panLang.Load One a)=Some(ValWord v) ->evaluate(Assign Local key(panLang.Load One a),s)=(r,t) ->Ykp r=true ->t=set_var key(ValWord v)s.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite R in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[reflexivity|discriminate].
Qed.
Lemma YaYY {F} (s:state 64 F)nodes i off key w:Ya s(strlit "nodes")nodes ->Ya s key i ->YfQ s nodes i off w ->memaddrs s(Yb1 nodes i(n2w off)) ->eval s(panLang.Load One(YIE key(n2w off)))=Some(ValWord w).
Proof.
intros B I V D;cbn[eval];rewrite(YDC _ _ _ _ _ B I).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold YfQ in V;rewrite V;reflexivity|contradiction].
Qed.
Definition Ylz {F} (s:state 64 F)nodes i off w:=YfQ s nodes i off w/\ memaddrs s(Yb1 nodes i(n2w off)).
Lemma YaYZ {F} (s t:state 64 F)nodes i bits b l h r:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->Ylz s nodes i 24 b -> (b<>bits ->Ylz s nodes i 8 l/\ Ylz s nodes i 16 h) ->evaluate(leaf_body,s)=(r,t) ->Ykp r=true ->b<>bits/\ (t=set_var(strlit "n") (ValWord l)s \/t=set_var(strlit "n") (ValWord h)s).
Proof.
intros B I Bits(Val&Dom)Links E Repeats.
pose proof(YaYY s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YIE in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in*.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaT.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yat;[discriminate|exact Bits]).
change(set_locals(locals s|+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as<- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|];destruct(Links Diff)as[(Vl&Dl) (Vh&Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yat;[discriminate|exact I]).
destruct(eval u _)as[[[v]|xs|nm xs]|]in Body;try(injection Body as<- <-;discriminate Repeats).
destruct(negb _)in Body.
+left;pose proof(YaYX _ _ u z _ r(YaYY u nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Ya5g;discriminate.
+right;pose proof(YaYX _ _ u z _ r(YaYY u nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Ya5g;discriminate.
Qed.
Import Qaz QlO Qbf Qe7 QQ.
Definition YaYa:=Ydp Yta leaf_body.
Lemma YaYb:YaYa=Some 39. Proof. vm_compute;reflexivity. Qed.
Definition YqH {F} (s:state 64 F)nodes bits(live:word 64->Prop) (tag:word 64->word 64) :=forall i,live i ->Ylz s nodes i 24(tag i) /\ w2n(tag i)<=w2n bits/\ (tag i<>bits ->exists l h,Ylz s nodes i 8 l/\ Ylz s nodes i 16 h/\ live l/\ live h/\ w2n(tag i)<w2n(tag l) /\ w2n(tag i)<w2n(tag h)).
Definition YaYc(bits tag:word 64):=1+(w2n bits-w2n tag).
Lemma YaYd {F} (s t:state 64 F)nodes bits live tag i r k:mapped s ->YqH s nodes bits live tag ->live i ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->evaluate(YBI,s)=(r,t) ->r<>Some TimeOut ->source_work YE YBI s=Some k ->k<=4+43*YaYc bits(tag i).
Proof.
intros M Order Live B K I Run Good Work.
set(inv:=fun(st:state 64 F)j=>mapped st/\ YqH st nodes bits live tag/\ Ya st(strlit "nodes")nodes/\ Ya st(strlit "keybits")bits/\ exists x,live x/\ Ya st(strlit "n")x/\ j=YaYc bits(tag x)).
eapply(Yn7 YE(YCX(strlit "n"))leaf_body inv 39); [|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact K|exists i;auto]]]]|exact Run|exact Good|exact Work].
intros st j v res u(Map&O&Nodes&Bits&x&Valid&X& ->)_ _ _ Body Nt;split.
- intros h H;exact(Yeg _ Yvz _ _ YaYb(dec_clock st)res u h Map Body Nt H).
- assert(Next:Ykp res=true ->exists m,m<YaYc bits(tag x) /\ inv u m).
{ intro Repeat;destruct(O _ Valid)as(Tag&Le&Edges).
destruct(decide(tag x=bits))as[Eq|Diff].
- destruct(YaYZ(dec_clock st)u nodes x bits(tag x)x x res Nodes X Bits Tag ltac:(contradiction)Body Repeat)as(Ne&_);contradiction.
- destruct(Edges Diff)as(l&h&L&H&VL&VH&LtL&LtH).
destruct(YaYZ(dec_clock st)u nodes x bits(tag x)l h res Nodes X Bits Tag ltac:(auto)Body Repeat)as(_& [->| ->]).
all:lazymatch goal with|- context[set_var _(ValWord ?child)_]=>exists(YaYc bits(tag child));split; [destruct(O child ltac:(assumption))as(_&bound&_);unfold YaYc;lia|unfold inv;split;[exact Map|split;[exact O|split;[apply Yat;[discriminate|exact Nodes]|split;[apply Yat;[discriminate|exact Bits]|exists child;split;[assumption|split;[apply YaT|reflexivity]]]]]]]end. }
destruct res as[res|];[destruct res|];try(apply Next;reflexivity);unfold YaYc;lia.
Qed.
Definition YaYe width:=4+43*(1+width).
Corollary YaYf {F} (s t:state 64 F)nodes bits live tag i r k width:mapped s ->YqH s nodes bits live tag ->live i ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->w2n bits<=width ->evaluate(YBI,s)=(r,t) ->r<>Some TimeOut ->source_work YE YBI s=Some k ->k<=YaYe width.
Proof.
intros M O V B K I Cap E Good W;pose proof(YaYd _ _ _ _ _ _ _ _ _ M O V B K I E Good W);unfold YaYc,YaYe in*;lia.
Qed.
End Qh3.
Module QsX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk Q7x Qbe QaR Qh3 QQ Qaz QbZ Qmv Qb4 QpF.
Definition YaYg:exp 64:=Panop Mul[Ye3 0;panLang.Const(n2w 8)].
Definition YaYh(root:word 64)width:=if bool_decide(root=n2w 0)then 4 else YaYe width.
Definition YK0(root:word 64)width:=7+(5+(5+(1+(YaYh root width+2)))).
Lemma Ydt {F} (s:state 64 F)tab off w:Ya s(strlit "t")tab ->memaddrs s(tab+n2w off)%w ->Yl s tab off=panSem.Word w ->eval s(Ye3 off)=Some(ValWord w).
Proof.
intros T D Cell;unfold Ye3;cbn[eval];rewrite(Ybg _ _ _ _ T).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[unfold Yl in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma YaYi {F} (s:state 64 F)nodes bits live tag root width:mapped s -> (root<>n2w 0 ->YqH s nodes bits live tag/\ live root) ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")root ->w2n bits<=width ->Qb4.Ybr s YBI(YaYh root width).
Proof.
intros M Tree N B Root Cap;unfold YaYh;destruct(bool_decide(root=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst root;intros r t k E Good Work.
rewrite YaR in Work;cbn[YBI work_layer]in Work.
unfold Yan,YCX in Work;cbn[eval]in Work;rewrite Root in Work.
change(Some 4=Some k)in Work;now injection Work as<-.
- assert(Diff:root<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Tree Diff)as[O L];intros r t k E Good Work.
exact(YaYf s t nodes bits live tag root r k width M O L N B Root Cap E Good Work).
Qed.
Theorem YaYj {F} (s:state 64 F)tab bytes nodes root live tag width:mapped s ->Ya s(strlit "t")tab -> (forall off w,(off,w)=(0,bytes) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) -> (root<>n2w 0 ->YqH s nodes(bytes*n2w 8)%w live tag/\ live root) ->w2n bytes*8<=width ->Qb4.Ybr s(Yh guestFn_htab_find_leaf) (YK0 root width).
Proof.
intros M T Header Tree Width r t k Run Good Work.
destruct(Header 0 bytes ltac:(auto))as[D0 H0].
destruct(Header 40 nodes ltac:(auto))as[D40 H40].
destruct(Header 56 root ltac:(auto))as[D56 H56].
unfold YK0.
eapply(Ypt(strlit "keybits")One YaYg _ s t r k _);[|exact Run|exact Good|exact Work].
intros bits Vbits u o h U Ok H;unfold YaYg in Vbits;cbn[eval extra.OPT_MMAP]in Vbits;rewrite(Ydt _ _ _ _ T D0 H0)in Vbits.
change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Vbits;injection Vbits as<-.
set(s1:=set_var(strlit "keybits") (ValWord(bytes*n2w 8)%w)s)in*.
assert(T1:Ya s1(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
eapply(Ypt(strlit "nodes")One(Ye3 40)_ s1 u o h _);[|exact U|exact Ok|exact H].
intros nv Vn a b j A G J;rewrite(Ydt s1 tab 40 nodes T1 D40 H40)in Vn;injection Vn as<-.
set(s2:=set_var(strlit "nodes") (ValWord nodes)s1)in*.
assert(T2:Ya s2(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
eapply(Ypt(strlit "n")One(Ye3 56)_ s2 a b j _);[|exact A|exact G|exact J].
intros rv Vr c d z C Nt Z;rewrite(Ydt s2 tab 56 root T2 D56 H56)in Vr;injection Vr as<-.
set(entry:=set_var(strlit "n") (ValWord root)s2)in*.
refine((Yr7 entry YBI(panLang.Return(Var Local(strlit "n"))) (YaYh root width)2 _ _)d c z C Nt Z).
- apply(YaYi entry nodes(bytes*n2w 8)%w live tag root width);[exact M|exact Tree| | |apply YaT|].
+apply Yat;[discriminate|apply YaT].
+apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]].
+unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8.
eapply N.le_trans;[apply N.Div0.mod_le;discriminate|exact Width].
- intros mid _ res endst total _ _ W;rewrite YaR in W;injection W as<-;reflexivity.
Qed.
End QsX.
Module QeM.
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
Import QT QU Qam Qil Qe2 Qbe Qh3 QsX QaI QaN QZ.
Open Scope N_scope.
Definition YaYk:prog 64:=match Yh guestFn_htab_new_leaf with|DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Dec _ _ _(Seq _ q))))))))=>q|_=>panLang.Skip end.
Definition YaYl:exp 64:=Panop Mul[Var Local(strlit "klen");Const(n2w 8)].
Definition YaYm:exp 64:=Op Add[Ye3 48;Panop Mul[Var Local(strlit "pos");Const(n2w 8)]].
Definition YfR(order pos:word 64):=(order+pos*n2w 8)%w.
Lemma YaYn:YaYk=Seq(panLang.Store(YIE(strlit "n") (n2w 24))YaYl) (Seq(panLang.Store YaYm(Var Local(strlit "n"))) (Seq(panLang.Store(increment(strlit "t") (n2w 24)) (increment(strlit "pos") (n2w 1))) (panLang.Return(Var Local(strlit "n"))))).
Proof. reflexivity. Qed.
Lemma YaYo {F} (s:state 64 F)order pos:eval s(Ye3 48)=Some(ValWord order) ->Ya s(strlit "pos")pos ->eval s YaYm=Some(ValWord(YfR order pos)).
Proof.
intros O P;unfold YaYm;cbn[eval extra.OPT_MMAP];rewrite O,P.
change(Some(ValWord(order+((pos*n2w 8)+n2w 0))%w)=Some(ValWord(YfR order pos)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YaYp {F} (s t:state 64 F)tab nodes idx bytes pos order ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yl s tab 48=panSem.Word order ->let tag:=Yb1 nodes idx(n2w 24)in let ordinal:=YfR order pos in(tab+n2w 48)%w<>tag ->tag<>ordinal ->tag<>(tab+n2w 24)%w ->ordinal<>(tab+n2w 24)%w ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\ Ylz t nodes idx 24(bytes*n2w 8)%w/\ memory t ordinal=panSem.Word idx/\ Yl t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YaYn in E.
destruct(YcV _ _ _ _ _ _ E)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbQ _ _ _ _ _ _(YDC s _ _ _(n2w 24)B I)Bits Mark)as(Mapped&Tag&Other).
destruct(Ybm _ _ _ _ Mark)as(Lu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(Ye3 48)=Some(ValWord order)).
{ apply(Ydt _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yl;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YbQ _ _ _(Var Local(strlit "n"))_ _(YaYo _ _ _ Ord Pu)Iu Index)as(_&At&NotAt).
destruct(Ybm _ _ _ _ Index)as(Lv&_).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcV _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(YbQ _ _ _ _ _ _(Ybg v _ _(n2w 24)Tv) (Ybg v _ _(n2w 1)Pv)Count)as(_&New&NotCount).
destruct(Ybm _ _ _ _ Count)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|split;[split|split]].
- unfold YfQ;change(memory z tag=panSem.Word(bytes*n2w 8)%w);rewrite NotCount,NotAt by assumption;exact Tag.
- change(memaddrs z tag);rewrite(proj1(evaluate_invariants _ _ _ _ Count)),(proj1(evaluate_invariants _ _ _ _ Index)),Du;exact Mapped.
- change(memory z ordinal=panSem.Word idx);rewrite NotCount by exact Sep3;exact At.
- exact New.
Qed.
Import Qao.
Definition YaYq:=Seq(panLang.Store(increment(strlit "t") (n2w 56)) (Var Local(strlit "nl"))) (panLang.Return(Const(n2w 0))).
Lemma YaYr {F} (s t:state 64 F)tab nodes idx bits ret:Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->Ylz s nodes idx 24 bits ->Yb1 nodes idx(n2w 24)<>(tab+n2w 56)%w ->evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0) /\ Yl t tab 56=panSem.Word idx/\ YqH t nodes bits(fun i=>i=idx) (fun _=>bits).
Proof.
intros T I(Tag&Dom)Diff E;destruct(YcV _ _ _ _ _ _ E)as(u&Put&End).
destruct(YbQ _ _ _(Var Local(strlit "nl"))_ _(Ybg _ _ _(n2w 56)T)I Put)as(_&Root&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|split;[exact Root|]];intros i ->;split;[split|split].
- unfold YfQ;change(memory u(Yb1 nodes idx(n2w 24))=panSem.Word bits);rewrite Other by exact Diff;exact Tag.
- change(memaddrs u(Yb1 nodes idx(n2w 24)));rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Dom.
- reflexivity.
- contradiction.
Qed.
Definition YqE:=match Yh guestFn_htab_set with|Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ arm _)_))))=>arm|_=>panLang.Skip end.
End QeM.
Module Qh5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qax Qa1 QaB Qam QaN Qa6 QcG QZ.
Open Scope N_scope.
Local Opaque evaluate.
Definition hfield off:=increment(strlit "t") (n2w off).
Definition write_field off(e:exp 64):=panLang.Store(hfield off)e.
Definition YaYs cap:YaAS:=[(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,cap)].
Definition YaYt:=Seq(write_field 56(Const(n2w 0))) (Seq(write_field 64(Const(n2w 1))) (Seq(write_field 72(Const(n2w 0))) (Seq(write_field 80(Var Local(strlit "ncap"))) (panLang.Return(Var Local(strlit "t")))))).
Definition YaYu:exp 64:=Panop Mul[Op Add[Var Local(strlit "ncap");Const(n2w 1)];Const(n2w 8)].
Definition YaYv f:=DecCall(strlit "order")One f[YaYu] (Seq(write_field 48(Var Local(strlit "order")))YaYt).
Lemma YaYw {F} (s:state 64 F)tab cap:Ya s(strlit "t")tab ->Ya s(strlit "ncap")cap ->store_trace s tab(ValWord tab) (YaYs cap)YaYt.
Proof.
unfold Ya;intros T C;cbv[YaYt YaYs write_field store_trace hfield increment];repeat(split;[trace_field|]);trace_field.
Qed.
Lemma YaYx {F} (s t:state 64 F)off v:evaluate(write_field off v,s)=(None,t) ->exists tab,Ya s(strlit "t")tab.
Proof.
unfold write_field,hfield;rewrite evaluate_eqn;cbn[evaluate_body increment eval extra.OPT_MMAP].
destruct(FLOOKUP(locals s) (strlit "t"))as[[[tab]|xs|nm xs]|]eqn:T;try discriminate;intro;exists tab;exact T.
Qed.
Lemma YaYy {F} (s:state 64 F)vs:extra.OPT_MMAP(eval s) [YaYu]=Some vs ->exists cap,Ya s(strlit "ncap")cap.
Proof.
cbn[extra.OPT_MMAP YaYu eval];destruct(FLOOKUP(locals s) (strlit "ncap"))as[[[cap]|xs|nm xs]|]eqn:C;try discriminate;intro;exists cap;exact C.
Qed.
Definition YaYz {F} (t:state 64 F)ret:=exists tab cap,ret=ValWord tab/\ Yl t tab 56=panSem.Word(n2w 0) /\ Yl t tab 64=panSem.Word(n2w 1) /\ Yl t tab 72=panSem.Word(n2w 0) /\ Yl t tab 80=panSem.Word cap.
Definition YaZ0 {F} p:=forall(s t:state 64 F)ret,evaluate(p,s)=(Some(panSem.Return ret),t) ->YaYz t ret.
Lemma YaZ1 {F} f:@YaZ0 F(YaYv f).
Proof.
intros s t ret E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&val&z&last&Args&_&_&Run& ->).
destruct(YaYy _ _ Args)as(cap&C).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YcV _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(YaYx _ _ 48 _ Put)as(tab&T).
destruct(Ybm _ _ _ _ Put)as(Loc&_).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Loc;exact T).
assert(Cu:Ya u(strlit "ncap")cap)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YaAT u u last _ _ _ _ ret eq_refl(YaYw _ _ _ Tu Cu)Tail)as(-> &_&M).
exists tab,cap;split;[reflexivity|];unfold Yl;change(memory(YcU s last(strlit "order")))with(memory last).
repeat split; (rewrite M,YV0;[reflexivity|vm_compute;reflexivity|repeat constructor]).
Qed.
Lemma YaZ2 {F} k sh e q: @YaZ0 F q -> @YaZ0 F(Dec k sh e q).
Proof.
intros H s t v E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&z&_&R& ->);exact(H _ _ _ R).
Qed.
Lemma YaZ3 {F} k sh f es q: @YaZ0 F q -> @YaZ0 F(DecCall k sh f es q).
Proof.
intros H s t v E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&_&_&_&R& ->);exact(H _ _ _ R).
Qed.
Lemma YaZ4 {F} p q:falls_through p=true -> @YaZ0 F q -> @YaZ0 F(Seq p q).
Proof.
intros Fall H s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:L in E;[injection E as -> ->;exact(False_ind _(YiD p Fall _ _ _ L))|exact(H _ _ _ E)].
Qed.
Ltac check_constructor_root:=repeat first[apply YaZ1|apply YaZ3|apply YaZ2|apply YaZ4;[reflexivity|]].
End Qh5.
Module QpB.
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
Import QT QU Qam Qil Qbe QsX QaI QaN QZ.
Open Scope N_scope.
Import Qh5 QN Qa6.
Local Opaque evaluate Yi.
Import Qh5 Qa1.
Definition YGG:exp 64:=Cmp NotEqual(Var Local(strlit "f")) (Const(n2w 0)).
Definition Yy7:exp 64:=Cmp Lower(Ye3 80) (Var Local(strlit "next")).
Lemma YaZ5 {F} (s t:state 64 F)e yes q r:eval s e=Some(ValWord(n2w 0)) ->evaluate(Seq(If e yes panLang.Skip)q,s)=(r,t) ->evaluate(q,s)=(r,t).
Proof.
intro V;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite V.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;rewrite(evaluate_eqn panLang.Skip);exact(fun E=>E).
Qed.
Import Qap Qaz.
Lemma YaZ6 {F} (s:state 64 F)k e p w:eval s e=Some(ValWord w) ->block_run YE(Dec k One e p)s=YiK(1+operand_steps e) (block_run YE p(set_var k(ValWord w)s)).
Proof. intro V;cbn[block_run];rewrite V.
assert(B:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite B;reflexivity. Qed.
Lemma YaZ7 {F} (s:state 64 F)e yes q:eval s e=Some(ValWord(n2w 0)) ->block_run YE(Seq(If e yes panLang.Skip)q)s=YiK 1(YnW(Some(2+operand_steps e)) (block_run YE q s)).
Proof.
intro V;cbn[block_run];rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite V.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;rewrite(evaluate_eqn panLang.Skip).
cbn[ValWord evaluate_body YE YiK option_map].
assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity);rewrite Z;cbn[negb YiK option_map].
change(YiK 1(YnW(Some((1+operand_steps e)+1)) (block_run YE q s))=YiK 1(YnW(Some(2+operand_steps e)) (block_run YE q s))).
replace(1+operand_steps e+1)with(2+operand_steps e)by lia;reflexivity.
Qed.
Theorem YaZ8 {F} (s t:state 64 F)tab next cap ret:Ya s(strlit "t")tab -> (forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) ->w2n next<=w2n cap ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ Yl t tab 64=panSem.Word(next+n2w 1)%w/\ (forall a,a<>(tab+n2w 64)%w ->memory t a=memory s a) /\ source_work YE(Yh guestFn_htab_new_node)s=Some 40.
Proof.
intros T Fields Bound Run.
destruct(Fields _ _(or_introl eq_refl))as(Df&Mf).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Mn).
destruct(Fields _ _(or_intror(or_intror eq_refl)))as(Dc&Mc).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
change(eval s(Ye3 72)=Some f)in Read.
rewrite(Ydt s tab 72 _ T Df Mf)in Read;injection Read as<-.
set(u:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(Tu:Ya u(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Fz:eval u YGG=Some(ValWord(n2w 0))).
{ cbn[YGG eval];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply(YaZ5 _ _ _ _ _ _ Fz)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last2&Read&Tail& ->).
change(eval u(Ye3 64)=Some v)in Read.
rewrite(Ydt u tab 64 next Tu Dn Mn)in Read;injection Read as<-.
set(v:=set_var(strlit "next") (ValWord next)u)in*.
assert(Tv:Ya v(strlit "t")tab)by(apply Yat;[discriminate|exact Tu]).
assert(NoGrow:eval v Yy7=Some(ValWord(n2w 0))).
{ unfold Yy7;cbn[eval];rewrite(Ydt v tab 80 cap Tv Dc Mc);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "next"=strlit "next"))as[_|Bad];[|contradiction];cbn[ValWord word_cmp]. rewrite word_lo_w2n;destruct(N.ltb_spec(w2n cap) (w2n next));[lia|reflexivity]. }
apply(YaZ5 _ _ _ _ _ _ NoGrow)in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&finish&Read&Writes& ->).
change(eval v(Ye3 64)=Some n)in Read.
rewrite(Ydt v tab 64 next Tv Dn Mn)in Read;injection Read as<-.
set(w:=set_var(strlit "n") (ValWord next)v)in*.
assert(Tw:Ya w(strlit "t")tab)by(apply Yat;[discriminate|exact Tv]).
pose proof(YaT v(strlit "n")next)as Nw.
destruct(YcV _ _ _ _ _ _ Writes)as(z&Put&End).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _(n2w 64)Tw) (Ybg w _ _(n2w 1)Nw)Put)as(_&Slot&Outside).
destruct(Ybm _ _ _ _ Put)as(L&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;change(Ya w(strlit "n")next)in Nw;rewrite L,Nw in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
repeat split;try assumption;try reflexivity.
apply YaDP;cbn[Yh guestFn_htab_new_node body].
erewrite YaZ6 by exact(Ydt _ _ _ _ T Df Mf);fold u.
erewrite YaZ7 by exact Fz.
erewrite YaZ6 by exact(Ydt _ _ _ _ Tu Dn Mn);fold v.
erewrite YaZ7 by exact NoGrow.
erewrite YaZ6 by exact(Ydt _ _ _ _ Tv Dn Mn);fold w.
cbn[block_run];rewrite Put;reflexivity.
Qed.
Theorem YaZ9 {F} (s t:state 64 F)tab next cap ret:Ya s(strlit "t")tab -> (forall off w,(off,w)=(72,n2w 0) \/ (off,w)=(64,next) \/ (off,w)=(80,cap) ->memaddrs s(tab+n2w off)%w/\ Yl s tab off=panSem.Word w) ->w2n next<=w2n cap ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ Yl t tab 64=panSem.Word(next+n2w 1)%w/\ (forall a,a<>(tab+n2w 64)%w ->memory t a=memory s a).
Proof. intros T H B E;destruct(YaZ8 _ _ _ _ _ _ T H B E)as(R&S&M&_);auto. Qed.
End QpB.
Module Qh4.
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
Import QT QU QN Qbb QaZ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrl Qbb Qap Qaz QBf Qb4 Qtv QsX Qil QZ.
Definition copy_call dst src len:prog 64:=Call(Some(None,None)) (strlit "memcpy") [dst;src;len].
Lemma copy_call_range {F} (s t:state 64 F)dst src len base size:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(copy_call dst src len,s)=(None,t) ->locals t=locals s/\ YdV s t(w2n base)size.
Proof.
intros C D Len Fit Room E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite D,Len in E;destruct(eval s src)as[v|];try discriminate E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup)in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memcpy,entry))as[[r|]u]eqn:R;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
split;[reflexivity|exact(YX7 entry u base size _ ltac:(reflexivity)ltac:(reflexivity)Fit Room R)].
Qed.
Lemma YaZA {F} (s:state 64 F)dst src len size:code s=Yi ->eval s len=Some(ValWord(n2w size)) ->size+32<dimword 64 ->Qb4.Ybr s(copy_call dst src len) (YE(copy_call dst src len)+(38+96*(size/8+size mod 8))).
Proof.
intros C Len Fit;apply YaXC;intros vs p ls sh A L;cbn[extra.OPT_MMAP]in A;rewrite Len in A.
destruct(eval s dst),(eval s src);try discriminate A;injection A as<-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
intros r t k _ _ W;eapply YaEb in W;[exact W|exact Fit|reflexivity].
Qed.
Definition Y1S:exp 64:=Op Add[Ye3 32;Panop Mul[Var Local(strlit "n");Var Local(strlit "stride")]].
Definition YaZB:=copy_call Y1S(Var Local(strlit "key")) (Var Local(strlit "klen")).
Theorem YaZC {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:code s=Yi ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 32)%w ->Yl s tab 32=panSem.Word keys ->Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->evaluate(YaZB,s)=(None,t) ->locals t=locals s/\ (forall off,off+8<=88 ->Yl t tab off=Yl s tab off) /\ (forall a,w2n nodes<=w2n a ->memory t a=memory s a) /\ Qb4.Ybr s YaZB(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s Y1S=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold Y1S;cbn[eval extra.OPT_MMAP];rewrite(Ydt _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yo keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t Y1S(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yo by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;right;rewrite Address;lia.
- pose proof(YaZA s Y1S(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
End Qh4.
