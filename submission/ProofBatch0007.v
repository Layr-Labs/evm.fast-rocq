From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0003 ProofBatch0001 ProofBatch0004 ProofBatch0002 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment bitstring byte.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common lab_to_target labLang wordLang backend lab_filter.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.cakeml.compiler.encoders.asm Require asm asmProps asmSem.
From InitE.InitE Require SourceSemantics Parameters NatE SubmissionModel Challenge Observations BaselineArtifactLayout BaselineCompiler.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require list_to_set.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.compiler.backend.semantics Require targetSem targetProps wordSem backendProps labSem labProps.
From InitE.Target Require ReducedTypes Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderStep ReducedEncoderPaths ReducedEncoderCases.
From Stdlib Require Lia Setoid NArith.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.encoders.riscv.proofs Require riscv_targetProof.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.integer Require integer_word.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.cakeml.misc Require misc.
From Galette.HOL.examples.l3_machine_code.riscv.model Require riscv.
From Galette.HOL.examples.l3_machine_code.riscv.step Require riscv_step.
From Galette.HOL.src.relation Require relation.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From InitE.Baseline Require Submission BootstrapComposition BootstrapEvaluator BootstrapSteps Metadata SubmissionFacts BootstrapMemory BootstrapProgram BootstrapPrefix BootstrapCopyLoop BootstrapCopyInvariant BootstrapCopyChecked BootstrapCodeFacts BootstrapTail BootstrapInitialRelation BootstrapFfiTrace.
From Galette.cakeml.semantics.proofs Require evaluateProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
From InitE.Compilation Require CompilerConfig Sections.

Module Qze0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzdd Qzde.
Open Scope N_scope.


Import asm.
Import Qzdc Qz7b Qz10 Qzc Qz17 Qz1b Qz72 Qz18 Qz78 Qz7d Qzce Qzd2.
Definition digit_expr key n : exp 64 :=RField n (Var Local key).
Definition shr_digit key n : exp 64 :=panLang.Shift ast.Lsr (digit_expr key n) (panLang.Const(n2w 1)).
Definition mixed_digit key n : exp 64 := Op Or [shr_digit key n;
panLang.Shift ast.Lsl (digit_expr key (N.succ n)) (panLang.Const(n2w 63))].
Definition shift_four key :=panLang.RStruct [mixed_digit key 0;mixed_digit key 1;mixed_digit key 2;shr_digit key 3].
Definition half_guard key : exp 64 :=Cmp Equal (Op And [digit_expr key 0;panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition half_body key aux :=Seq (Assign Local key (shift_four key))
(panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_half") [Var Local aux;Var Local (strlit "m")]).




Definition holds_limbs {F} (s:state 64 F) key xs := FLOOKUP (locals s) key=Some(panSem.RStruct(List.map ValWord xs)).
Lemma shift_four_value {F} (s:state 64 F) key a b c d :
holds_limbs s key [a;b;c;d] ->
eval s (shift_four key)=Some(panSem.RStruct(List.map ValWord (half_limbs [a;b;c;d]))).
Proof.
unfold holds_limbs;intro H;cbn [shift_four mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(panSem.RStruct(List.map ValWord [word_or (word_lsr a 1) (word_or (word_lsl b 63) (n2w 0));
word_or (word_lsr b 1) (word_or (word_lsl c 63) (n2w 0));word_or (word_lsr c 1) (word_or (word_lsl d 63) (n2w 0));word_lsr d 1]))=
Some(panSem.RStruct(List.map ValWord(half_limbs [a;b;c;d])))).
rewrite !shifted_pair;reflexivity.
Qed.
Lemma active_not_one {F} (s:state 64 F) key a b c d w :
holds_limbs s key [a;b;c;d] -> eval s (half_guard key)=Some(ValWord w) -> w<>n2w 0 ->
limbs_value [a;b;c;d]<>1.
Proof.
intros H G NZ One;change (w2n a+radix*limbs_value [b;c;d]=1) in One.
assert (U:w2n a=1) by (unfold radix in One;lia).
assert (a=n2w 1) as -> by (apply word_eq_w2n;exact U).
unfold holds_limbs in H;cbn [half_guard digit_expr eval extra.OPT_MMAP] in G;rewrite H in G.
change (Some(ValWord(n2w 0))=Some(ValWord w)) in G;injection G as Eq;apply NZ;symmetry;exact Eq.
Qed.
Local Opaque evaluate.
Lemma call_preserves_limbs {F} (s t:state 64 F) key dst xs fn es r : key<>dst ->
holds_limbs s key xs -> evaluate(panLang.Call (Some(Some(Local,dst),None)) fn es,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> holds_limbs t key xs /\ r=None.
Proof.
intros D H E [->| ->];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (extra.OPT_MMAP _ _);try discriminate E;destruct (lookup_code _ _ _) as [[p [ls sh]]|];try discriminate E;
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p,_)) as [[r|] u];try destruct r;try discriminate E;
destruct (negb _) eqn:Check;try discriminate E;destruct (is_valid_value _ _ _ _) eqn:Valid;try discriminate E.
injection E as <-;split;[|reflexivity];unfold holds_limbs;cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact H.
Qed.
Lemma half_back {F} (s t:state 64 F) key aux a b c d r :
key<>aux -> holds_limbs s key [a;b;c;d] -> evaluate(half_body key aux,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> holds_limbs t key (half_limbs [a;b;c;d]).
Proof.
intros D H E back;unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E.
rewrite (shift_four_value _ _ _ _ _ _ H) in E.
destruct (is_valid_value _ _ _ _) eqn:V;[|destruct back as [->| ->];discriminate E].
eapply (fun K=>proj1 (call_preserves_limbs _ _ _ _ _ _ _ _ D K E back)).
unfold holds_limbs;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma half_log_decreases x : 1<x -> 0<N.div2 x /\ N.log2 (N.div2 x)<N.log2 x.
Proof.
destruct x as [|[p|p|]];intros P;try solve [inversion P].
- change (0<N.pos p /\ N.log2 (N.pos p)<N.log2 (2*N.pos p+1)).
rewrite N.log2_succ_double by lia;lia.
- change (0<N.pos p /\ N.log2 (N.pos p)<N.log2 (2*N.pos p)).
rewrite N.log2_double by lia;lia.
Qed.
Definition shift_inv {F} key (s:state 64 F) n := mapped s /\
exists a b c d,holds_limbs s key [a;b;c;d] /\ 0<limbs_value [a;b;c;d] /\
n=N.log2(limbs_value [a;b;c;d]).
Definition half_loop key aux :=While (half_guard key) (half_body key aux).
Lemma shift_positive_work {F} key aux price : key<>aux ->
@fine_budget F statement_steps (half_body key aux) price ->
forall (s:state 64 F) r t k n,shift_inv key s n -> evaluate(half_loop key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (half_loop key aux) s=Some k ->
k<=statement_steps (half_loop key aux)+(statement_steps (half_loop key aux)+price)*n.
Proof.
intros D Cost s r t k n I E nt W.
apply (ranked_fine_work statement_steps (half_guard key) (half_body key aux) (@shift_inv F key) price)
with (s:=s)(r:=r)(t:=t);try assumption.
intros st z v o u (M & a & b & c & d & A & P & ->) G NZ Clock B ok.
split;[intros j J;exact (Cost (dec_clock st) _ _ _ M B ok J)|].
pose proof (active_not_one _ _ _ _ _ _ _ A G NZ) as NotOne.
destruct (half_log_decreases (limbs_value [a;b;c;d]) ltac:(lia)) as [Pos Less].
assert (step:o=None \/ o=Some panSem.Continue ->
exists n,n<N.log2(limbs_value [a;b;c;d]) /\ shift_inv key u n).
{ intro back;pose proof (half_back (dec_clock st) u key aux a b c d o D A B back) as post.
exists (N.log2 (N.div2 (limbs_value [a;b;c;d])));split;[lia|].
split;[exact (mapped_preserved _ _ _ _ B M)|].
exists (half_word a b),(half_word b c),(half_word c d),(word_lsr d 1).
split;[exact post|].
change (0<limbs_value(half_limbs [a;b;c;d]) /\
N.log2 (N.div2(limbs_value [a;b;c;d]))=N.log2(limbs_value(half_limbs [a;b;c;d]))).
rewrite half_limbs_value;auto. }
destruct o as [o|];[destruct o|];try (apply step;auto);lia.
Qed.

Import Qzcf.
Definition half_helpers := [strlit "u256_add_carry";strlit "mod_half"].
Definition half_table := List.fold_left add_with_ticks half_helpers FEMPTY.
Lemma half_table_sound {F} : @normal_env F (normal_lookup half_table).
Proof.
apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)).
intros f args p ret n L Q;unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact (@normal_seed_sound F _ _ _ _ _ L Q).
Qed.
Local Opaque half_table.
Definition half_quote key aux :=
option_map (fun body=>let g:=statement_steps (half_loop key aux) in g+(g+body)*255)
(normal_quote (normal_lookup half_table) (half_body key aux)).
Theorem half_quote_sound {F} key aux price : key<>aux -> half_quote key aux=Some price ->
forall (s:state 64 F) a b c d,mapped s -> holds_limbs s key [a;b;c;d] ->
0<limbs_value [a;b;c;d] -> work_at s (half_loop key aux) price.
Proof.
intros D Q s a b c d M A P r t k E nt W;unfold half_quote in Q.
destruct (normal_quote _ _) as [cost|] eqn:C;[|discriminate Q];injection Q as <-.
pose proof (limbs_below_modulus [a;b;c;d]) as V;change (limbs_value [a;b;c;d]<2^256) in V.
apply (proj1 (N.log2_lt_pow2 _ _ P)) in V.
apply N.le_trans with (m:=statement_steps (half_loop key aux)+
(statement_steps (half_loop key aux)+cost)*(N.log2(limbs_value [a;b;c;d]))).
- eapply (@shift_positive_work F _ _ _ D (@normal_quote_sound F _ half_table_sound _ _ C) s r t k);try assumption.
split;[exact M|];exists a,b,c,d;auto.
- set (g:=statement_steps (half_loop key aux)).
change (g+(g+cost)*(N.log2(limbs_value [a;b;c;d]))<=g+(g+cost)*255).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End Qze0.

Module Qze1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzdd Qzde.
Open Scope N_scope.

Import Qzdf Qze0.
Definition packed (xs:list (word 64)) :=panSem.RStruct(List.map ValWord xs).
Local Opaque evaluate.
Lemma add_row {F} (s:state 64 F) key a b ci rest x y c r k :
let entry:=set_var key (word_pair (n2w 0) (n2w 0)) s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) -> eval entry ci=Some(ValWord c) ->
word_add_carry x y c=(r,k) ->
fst(evaluate(Dec key (Comb [One;One]) zero_pair
(Seq (Primitive key panLang.AddCarry [a;b;ci]) rest),s))=
fst(evaluate(rest,row_post s key r k)).
Proof.
intros entry A B C D;rewrite evaluate_eqn;cbn [evaluate_body].
change (eval s zero_pair) with (Some (word_pair (n2w 0) (n2w 0))).
cbn iota;match goal with |- context [bool_decide ?P]=>assert (Sh:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite Sh end.
change (set_locals (locals s |+ (key,word_pair (n2w 0)(n2w 0))) s) with entry.
rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Primitive _ _ _));cbn [evaluate_body extra.OPT_MMAP];rewrite A,B,C;cbn [option.OPTION_BIND].
change (pan_primop panLang.AddCarry [ValWord x;ValWord y;ValWord c]) with
(let '(lo,hi):=word_add_carry x y c in Some(word_pair lo hi));rewrite D.
assert (V:is_valid_value entry Local key (word_pair r k)=true).
{ unfold entry,is_valid_value;cbn [lookup_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|contradiction]. }
rewrite V;change (set_var key (word_pair r k) entry) with (row_post s key r k).
destruct (evaluate(rest,row_post s key r k));reflexivity.
Qed.
Theorem add_carry_returns {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
holds_limbs s (strlit "a") [a0;a1;a2;a3] -> holds_limbs s (strlit "b") [b0;b1;b2;b3] ->
exists r0 r1 r2 r3 k,fst(evaluate(function_body guestFn_u256_add_carry,s))=
Some(panSem.Return(packed [r0;r1;r2;r3;k])).
Proof.
unfold holds_limbs;intros A B.
destruct (word_add_carry a0 b0 (n2w 0)) as [r0 k0] eqn:L0.
destruct (word_add_carry a1 b1 k0) as [r1 k1] eqn:L1.
destruct (word_add_carry a2 b2 k1) as [r2 k2] eqn:L2.
destruct (word_add_carry a3 b3 k2) as [r3 k3] eqn:L3.
exists r0,r1,r2,r3,k3;cbn [function_body guestFn_u256_add_carry body];fold zero_pair.
erewrite (add_row _ _ _ _ _ _ a0 b0 (n2w 0) r0 k0);[|row_field|row_field|row_field|exact L0].
erewrite (add_row _ _ _ _ _ _ a1 b1 k0 r1 k1);[|row_field|row_field|row_field|exact L1].
erewrite (add_row _ _ _ _ _ _ a2 b2 k1 r2 k2);[|row_field|row_field|row_field|exact L2].
erewrite (add_row _ _ _ _ _ _ a3 b3 k2 r3 k3);[|row_field|row_field|row_field|exact L3].
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP row_post set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qze1.

Module Qze2.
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
Import Qz3 Qzdd Qzde.
Open Scope N_scope.

Import asm.
Import Qzdf Qze0 Qze1 Qz5 Qz17.
Definition quad a b c d:=packed [a;b;c;d].
Definition quad_shape :=Comb [One;One;One;One].
Definition five_shape :=Comb [One;One;One;One;One].
Definition pair_args (x y:mlstring) (a b:v 64) := FEMPTY |+ (x,a) |+ (y,b).
Local Opaque guest_table evaluate.
Lemma lookup_quads progname x y p sh a b c d e f g h : x<>y ->
FLOOKUP guest_table progname=Some([(x,quad_shape);(y,quad_shape)],(p,sh)) ->
lookup_code guest_table progname [quad a b c d;quad e f g h]=
Some(p,(pair_args x y (quad a b c d)(quad e f g h),sh)).
Proof.
intros D L;unfold lookup_code;rewrite L.
match goal with |- context [bool_decide ?P]=>assert (Q:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite Q end.
destruct (list.ALL_DISTINCT _) eqn:T;[reflexivity|].
exfalso;cbn [list.ALL_DISTINCT list.MAP List.map fst list.MEM] in T.
assert (Q0:bool_decide(x=y)=false) by (unfold bool_decide;destruct (decide _);congruence).
rewrite Q0 in T;discriminate.
Qed.
Definition five_shift key :=panLang.RStruct [mixed_digit key 0;mixed_digit key 1;mixed_digit key 2;mixed_digit key 3].
Lemma five_shift_value {F} (s:state 64 F) key a b c d k :
holds_limbs s key [a;b;c;d;k] -> eval s (five_shift key)=
Some(quad (half_word a b)(half_word b c)(half_word c d)(half_word d k)).
Proof.
unfold holds_limbs;intro H;cbn [five_shift mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(quad (word_or (word_lsr a 1)(word_or (word_lsl b 63)(n2w 0)))
(word_or (word_lsr b 1)(word_or (word_lsl c 63)(n2w 0)))
(word_or (word_lsr c 1)(word_or (word_lsl d 63)(n2w 0)))
(word_or (word_lsr d 1)(word_or (word_lsl k 63)(n2w 0))))=
Some(quad (half_word a b)(half_word b c)(half_word c d)(half_word d k))).
rewrite !shifted_pair;reflexivity.
Qed.
Definition quad_or_timeout (res:option (result 64)) :=
res=Some TimeOut \/ exists a b c d,res=Some(panSem.Return(quad a b c d)).
Definition half_tail:=match function_body guestFn_mod_half with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma add_carry_decl : FLOOKUP guest_table (strlit "u256_add_carry")=
Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_u256_add_carry,five_shape)).
Proof. vm_compute;reflexivity. Qed.

Lemma half_tail_total {F} (s:state 64 F) a b c d e f g h :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] ->
holds_limbs s (strlit "m") [e;f;g;h] ->
quad_or_timeout (fst(evaluate(half_tail,s))).
Proof.
intros C X M;unfold holds_limbs in X,M.
change (FLOOKUP (locals s) (strlit "x")=Some(quad a b c d)) in X;
change (FLOOKUP (locals s) (strlit "m")=Some(quad e f g h)) in M.
unfold half_tail;cbn [function_body guestFn_mod_half body];fold (five_shift (strlit "s")).
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];rewrite X,M,C.
cbn [option.OPTION_BIND];rewrite (lookup_quads (strlit "u256_add_carry") (strlit "a") (strlit "b") (function_body guestFn_u256_add_carry) five_shape a b c d e f g h ltac:(discriminate) add_carry_decl).
destruct (clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set (entry:=set_locals (pair_args (strlit "a") (strlit "b") (quad a b c d) (quad e f g h)) (dec_clock s)).
assert (A:holds_limbs entry (strlit "a") [a;b;c;d]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (B:holds_limbs entry (strlit "b") [e;f;g;h]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct (add_carry_returns entry _ _ _ _ _ _ _ _ A B) as (r0 & r1 & r2 & r3 & k & R).
destruct (evaluate(function_body guestFn_u256_add_carry,entry)) as [ret u];cbn [fst] in R;subst ret.
match goal with |- context[andb ?x ?y]=>change x with (bool_decide(five_shape=five_shape));
change y with (bool_decide(five_shape=five_shape)) end.
assert (Shape:bool_decide(five_shape=five_shape)=true) by (apply bool_decide_spec;reflexivity).
rewrite Shape;cbn [andb].
set (st:=set_var (strlit "s") (packed [r0;r1;r2;r3;k]) (set_locals (locals s) u)).
assert (S:holds_limbs st (strlit "s") [r0;r1;r2;r3;k]) by
(unfold holds_limbs,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];match goal with |- context[eval st ?body]=>change body with (five_shift (strlit "s")) end;
rewrite (five_shift_value _ _ _ _ _ _ _ S).
right;eexists _,_,_,_;reflexivity.
Qed.

Theorem mod_half_total {F} (s:state 64 F) a b c d e f g h :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] ->
holds_limbs s (strlit "m") [e;f;g;h] ->
quad_or_timeout (fst(evaluate(function_body guestFn_mod_half,s))).
Proof.
intros C X M.
change (quad_or_timeout (fst(evaluate(Seq
(If (half_guard(strlit "x")) (panLang.Return(shift_four(strlit "x"))) panLang.Skip) half_tail,s)))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert (G:exists w,eval s (half_guard(strlit "x"))=Some(ValWord w)).
{ unfold holds_limbs in X;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as [w G];rewrite G;cbn [ValWord].
destruct (negb _) eqn:T.
- rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];rewrite (shift_four_value _ _ _ _ _ _ X).
right;eexists _,_,_,_;reflexivity.
- rewrite (evaluate_eqn panLang.Skip);exact (half_tail_total s _ _ _ _ _ _ _ _ C X M).
Qed.
End Qze2.

Module Qze3.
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
Import Qz3 Qzdd Qzde.
Open Scope N_scope.

Import asm.
Import Qzdf Qze0 Qze1 Qz5 Qz17.
Import Qze2 Qzd2.
Definition has_quad {F} (s:state 64 F) k:=exists a b c d,holds_limbs s k [a;b;c;d].
Definition zero_words:list(word 64) := [n2w 0;n2w 0;n2w 0;n2w 0].
Definition zero_halving {F} (s:state 64 F) key aux := code s=guest_table /\ holds_limbs s key zero_words /\
has_quad s aux /\ has_quad s (strlit "m").
Definition set_half aux : prog 64 := panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_half")
[Var Local aux;Var Local(strlit "m")].
Lemma half_decl : FLOOKUP guest_table (strlit "mod_half")=Some([(strlit "x",quad_shape);(strlit "m",quad_shape)],
(function_body guestFn_mod_half,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma set_half_normal {F} (s:state 64 F) aux r t :
code s=guest_table -> has_quad s aux -> has_quad s (strlit "m") ->
evaluate(set_half aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ has_quad t aux /\ (forall name,name<>aux -> FLOOKUP (locals t) name=FLOOKUP (locals s) name).
Proof.
intros C (a & b & c & d & A) (e & f & g & h & M) E ok.
unfold holds_limbs in A,M;change (FLOOKUP (locals s) aux=Some(quad a b c d)) in A;
change (FLOOKUP (locals s)(strlit "m")=Some(quad e f g h)) in M.
unfold set_half in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;rewrite A,M,C in E.
cbn [option.OPTION_BIND] in E;rewrite (lookup_quads (strlit "mod_half") (strlit "x") (strlit "m")
(function_body guestFn_mod_half) quad_shape a b c d e f g h ltac:(discriminate) half_decl) in E.
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
set (entry:=set_locals (pair_args (strlit "x") (strlit "m") (quad a b c d) (quad e f g h)) (dec_clock s)) in *.
assert (X:holds_limbs entry (strlit "x") [a;b;c;d]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Y:holds_limbs entry (strlit "m") [e;f;g;h]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof (mod_half_total entry _ _ _ _ _ _ _ _ C X Y) as T.
destruct (evaluate(function_body guestFn_mod_half,entry)) as [out u];cbn [fst] in T.
destruct T as [->|(i & j & k & l & ->)];[injection E as <- <-;contradiction|].
assert (Sh:bool_decide(shape_of (quad i j k l)=quad_shape)=true) by (apply bool_decide_spec;reflexivity).
assert (V:is_valid_value s Local aux (quad i j k l)=true).
{ unfold is_valid_value;cbn [lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity. }
rewrite Sh,V in E;injection E as <- <-;split;[reflexivity|];split.
- exists i,j,k,l;unfold holds_limbs;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity.
- intros name D;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.

Lemma zero_guard {F} (s:state 64 F) key : holds_limbs s key zero_words ->
eval s (half_guard key)=Some(ValWord(n2w 1)).
Proof. unfold holds_limbs;intro Z;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite Z;reflexivity. Qed.
Lemma zero_shift {F} (s:state 64 F) key : holds_limbs s key zero_words ->
evaluate(Assign Local key (shift_four key),s)=(None,s).
Proof.
intro Z;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (shift_four_value _ _ _ _ _ _ Z).
change (half_limbs zero_words) with zero_words.
assert (V:is_valid_value s Local key (packed zero_words)=true).
{ unfold is_valid_value;cbn [lookup_kvar];unfold holds_limbs in Z;rewrite Z;apply bool_decide_spec;reflexivity. }
change ((if is_valid_value s Local key (packed zero_words) then (None,set_var key (packed zero_words) s)
else (Some (@Error 64),s))=(None,s)).
rewrite V;unfold set_var.
assert (L:locals s |+ (key,packed zero_words)=locals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|D];[symmetry;exact Z|reflexivity]. }
rewrite L;destruct s;reflexivity.
Qed.
Lemma zero_body_keeps {F} (s t:state 64 F) key aux r : key<>aux -> strlit "m"<>aux ->
zero_halving s key aux -> evaluate(half_body key aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ zero_halving t key aux.
Proof.
intros D DM (C & Z & A & M) E nt;pose proof (evaluate_code_invariant _ _ _ _ E) as Code.
unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(zero_shift _ _ Z) in E.
destruct (set_half_normal s aux r t C A M E nt) as [-> [A' Keep]].
split;[reflexivity|];split;[congruence|];split.
- unfold holds_limbs;rewrite Keep by exact D;exact Z.
- split;[exact A'|];destruct M as (a & b & c & d & M);exists a,b,c,d;unfold holds_limbs;rewrite Keep by exact DM;exact M.
Qed.
Theorem zero_loop_timeout {F} key aux (s:state 64 F) : key<>aux -> strlit "m"<>aux ->
zero_halving s key aux -> fst(evaluate(half_loop key aux,s))=Some TimeOut.
Proof.
intros D DM;remember (clock s) as n eqn:N;revert s N.
induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s Eq I.
unfold half_loop;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (zero_guard _ _ (proj1(proj2 I))).
cbn [ValWord bool_decide negb];destruct (clock s=?0) eqn:Clock;[reflexivity|].
apply N.eqb_neq in Clock;rewrite fix_clock_evaluate.
destruct (evaluate(half_body key aux,dec_clock s)) as [r u] eqn:Body.
destruct (classical_dec (r=Some TimeOut)) as [->|nt];[reflexivity|].
destruct (zero_body_keeps (dec_clock s) u _ _ r D DM I Body nt) as [-> J].
pose proof (evaluate_clock _ _ _ _ Body) as Bound;cbn [dec_clock set_clock clock] in Bound.
apply (IH (clock u) ltac:(lia) u eq_refl J).
Qed.

Lemma zero_quad_digits (a b c d:word 64) : limbs_value [a;b;c;d]=0 -> [a;b;c;d]=zero_words.
Proof.
cbn [limbs_value];intro Z;unfold zero_words;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change (w2n w=0);lia end.
Qed.
Theorem typed_half_quote_sound {F} key aux price : key<>aux -> strlit "m"<>aux ->
half_quote key aux=Some price -> forall (s:state 64 F),mapped s -> has_quad s key ->
has_quad s aux -> has_quad s (strlit "m") -> work_at s (half_loop key aux) price.
Proof.
intros D DM Q s M (a & b & c & d & H) A Mod.
destruct (N.eq_dec (limbs_value [a;b;c;d]) 0) as [Z|P].
- rewrite (zero_quad_digits _ _ _ _ Z) in H.
pose proof (zero_loop_timeout key aux s D DM (conj (proj1 M) (conj H (conj A Mod)))) as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- exact (@half_quote_sound F key aux price D Q s a b c d M H ltac:(lia)).
Qed.
End Qze3.

Module Qze4.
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
Import Qz3 Qzdd Qzde.
Open Scope N_scope.

Import asm.
Import Qzdf Qze0 Qze1 Qz5 Qz17.
Import Qze2 Qze3.
Definition is_quad (v0:v 64):=exists a b c d,v0=quad a b c d.
Local Opaque evaluate guest_table.
Lemma returned_row {F} (s:state 64 F) name es rest w :
row_result (Dec name (Comb [One;One]) zero_pair (Seq (Primitive name panLang.AddCarry es) rest)) s=Some w ->
exists lo hi,row_result rest (row_post s name lo hi)=Some w.
Proof.
cbn [row_result];change (eval s zero_pair) with (Some (word_pair (n2w 0)(n2w 0)));cbn iota.
destruct (extra.OPT_MMAP _ es) as [args|];[|discriminate].
cbn [pan_primop];destruct (_ && _)%bool;[|discriminate].
destruct (word_add_carry _ _ _) as [lo hi];intros R;exists lo,hi;exact R.
Qed.
Ltac quad_rows d s t w E :=
let Q:=fresh "Q" in pose proof (row_result_sound (function_body d) eq_refl s t w E) as Q;
cbn [function_body d body] in Q;fold zero_pair in Q;
do 4 (let lo:=fresh "lo" in let hi:=fresh "hi" in apply returned_row in Q;destruct Q as (lo & hi & Q));
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;eexists _,_,_,_;reflexivity.
Lemma add_returns_quad {F} (s t:state 64 F) w : evaluate(function_body guestFn_u256_add,s)=(Some(panSem.Return w),t) -> is_quad w.
Proof. intro E;quad_rows guestFn_u256_add s t w E. Qed.
Lemma sub_returns_quad {F} (s t:state 64 F) w : evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) -> is_quad w.
Proof. intro E;quad_rows guestFn_u256_sub s t w E. Qed.

Definition returns_quad {F} fn :=forall (args:list(v 64)) p ls sh,
lookup_code guest_table fn args=Some(p,(ls,sh)) ->
forall (s t:state 64 F) w,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return w),t) -> is_quad w.
Lemma locate_quad {F} fn params p sh : FLOOKUP guest_table fn=Some(params,(p,sh)) ->
(forall (s t:state 64 F) w,code s=guest_table -> evaluate(p,s)=(Some(panSem.Return w),t) -> is_quad w) ->
@returns_quad F fn.
Proof.
intros D P args q ls ret L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- _ <-;exact P|discriminate L].
Qed.
Lemma add_quad {F} : @returns_quad F (strlit "u256_add").
Proof.
eapply locate_quad with (p:=function_body guestFn_u256_add)(params:=[(strlit "a",quad_shape);(strlit "b",quad_shape)])(sh:=quad_shape);
[vm_compute;reflexivity|intros; eapply add_returns_quad;eassumption].
Qed.
Lemma sub_quad {F} : @returns_quad F (strlit "u256_sub").
Proof.
eapply locate_quad with (p:=function_body guestFn_u256_sub)(params:=[(strlit "a",quad_shape);(strlit "b",quad_shape)])(sh:=quad_shape);
[vm_compute;reflexivity|intros; eapply sub_returns_quad;eassumption].
Qed.

Lemma updated_local {F} (s t:state 64 F) key f es :
evaluate(panLang.Call (Some(Some(Local,key),None)) f es,s)=(None,t) ->
exists args p ls sh ret u,extra.OPT_MMAP (eval s) es=Some args /\
lookup_code (code s) f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u) /\
locals t=(locals s |+ (key,ret)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ es) as [args|] eqn:A;[|discriminate E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,_)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;do 6 eexists;repeat split;eassumption || reflexivity.
Qed.
Lemma quad_assigned {F} (s t:state 64 F) key fn es : @returns_quad F fn -> code s=guest_table ->
evaluate(panLang.Call (Some(Some(Local,key),None)) fn es,s)=(None,t) -> has_quad t key.
Proof.
intros P C E;destruct (updated_local _ _ _ _ _ E) as (args & p & ls & sh & ret & u & A & L & B & Loc).
rewrite C in L;destruct (P _ _ _ _ L (set_locals ls (dec_clock s)) u ret C B) as (a & b & c & d & ->).
exists a,b,c,d;unfold holds_limbs;rewrite Loc,FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity.
Qed.
Lemma scoped_call {F} (s t:state 64 F) key shape f es tail r :
r=None \/ (exists w,r=Some(panSem.Return w)) ->
evaluate(DecCall key shape f es tail,s)=(r,t) ->
exists args p ls sh ret u v,extra.OPT_MMAP (eval s) es=Some args /\
lookup_code (code s) f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u) /\
evaluate(tail,set_var key ret (set_locals (locals s) u))=(r,v) /\
locals t=res_var (locals v) (key,FLOOKUP (locals s) key).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
Ltac wrong R E := destruct R as [->|[? ->]];discriminate E.
destruct (extra.OPT_MMAP _ es) as [args|] eqn:A;[|wrong R E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|wrong R E].
destruct (clock s=?0);[wrong R E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,_)) as [[res|] u] eqn:B;[destruct res|];try solve [wrong R E].
destruct (_ && _)%bool;[|wrong R E];destruct (evaluate(tail,_)) as [out last] eqn:T;
injection E as -> <-;do 7 eexists;repeat split;eassumption || reflexivity.
Qed.

Lemma assigned_no_control {F} (s t:state 64 F) dst fn es r :
evaluate(panLang.Call(Some(Some(Local,dst),None))fn es,s)=(Some r,t) ->
match r with panSem.Return _|panSem.Break|panSem.Continue=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[destruct (lookup_code _ _ _) as [[p [ls sh]]|]|];
try (intros [= <- _];exact I).
destruct (clock s=?0);[intros [= <- _];exact I|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[out|] u];try destruct out;try (intros [= <- _];exact I).
destruct (negb _);[intros [= <- _];exact I|];destruct (is_valid_value _ _ _ _);[discriminate|intros [= <- _];exact I].
Qed.
Lemma mod_sub_quad {F} : @returns_quad F (strlit "mod_sub").
Proof.
eapply locate_quad with (p:=function_body guestFn_mod_sub)
(params:=[(strlit "x",quad_shape);(strlit "y",quad_shape);(strlit "m",quad_shape)])(sh:=quad_shape).
{ vm_compute;reflexivity. }
intros s t w Code Run;cbn [function_body guestFn_mod_sub body] in Run.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Run)
as (args & cmp & ls & sh & lt0 & u & end0 & A & L & Compare & Tail & Loc).
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Compare) Code) as Cu.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Tail)
as (args2 & subp & ls2 & sh2 & diff & v0 & end2 & A2 & L2 & Sub & Finish & Loc2).
match type of Sub with evaluate(?p,set_locals ?ls (dec_clock ?st))=_ =>
match goal with L:lookup_code (code st) (strlit "u256_sub") _=Some(p,_) |- _ =>
change (code st) with (code u) in L;rewrite Cu in L;
destruct (@sub_quad F _ _ _ _ L (set_locals ls (dec_clock st)) _ _ Cu Sub)
as (a & b & c & d & ->) end end.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Sub) Cu) as Cv.
rewrite evaluate_eqn in Finish;cbn [evaluate_body] in Finish;rewrite fix_clock_evaluate in Finish.
match type of Finish with context[evaluate(If _ _ _,?st)]=>set (entry:=st) in * end.
assert (D:has_quad entry (strlit "d")) by
(exists a,b,c,d;unfold holds_limbs,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (If _ _ _)) in Finish;cbn [evaluate_body] in Finish.
destruct (eval entry _) as [[[z]|vs|nm vs]|];try discriminate Finish.
assert (Ret:forall st:state 64 F,has_quad st (strlit "d") ->
forall t,evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return w),t) -> is_quad w).
{ intros st (i & j & k & l & H) last E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;
unfold holds_limbs in H;rewrite H in E;destruct (_<=?_) in E;[injection E as <- _;eexists _,_,_,_;reflexivity|discriminate E]. }
destruct (negb _) eqn:G in Finish.
- destruct (evaluate(panLang.Call _ _ _,entry)) as [[r|] last] eqn:C.
+ injection Finish as -> _;exact (False_rect _ (assigned_no_control _ _ _ _ _ _ C)).
+ exact (Ret _ (quad_assigned entry last _ _ _ add_quad Cv C) _ Finish).
- rewrite (evaluate_eqn panLang.Skip) in Finish;exact (Ret entry D _ Finish).
Qed.
End Qze4.

Module Qze5.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

(** Check a straight-line frame constructor that returns one of its locals. *)
Definition frame_statement (p:prog 64) :=
match p with Assign Global _ _ | Store _ _ | Call (Some(_,None)) _ _=>true | _=>false end.
Fixpoint returns_binding key (p:prog 64) :=
match p with
| panLang.Return (Var Local x)=>bool_decide(x=key)
| Seq a b=>frame_statement a && framed key a && returns_binding key b
| DecCall x _ _ _ b=>negb(bool_decide(x=key)) && returns_binding key b
| _=>false end.
Lemma frame_statement_exit {F} p : frame_statement p=true -> forall (s t:state 64 F) v,
evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
destruct p;intros C st t ret E;try discriminate C.
- destruct v;try discriminate C;exact (ordinary_code_sound (Assign _ _ _) eq_refl _ _ _ E).
- exact (ordinary_code_sound (Store _ _) eq_refl _ _ _ E).
- destruct o as [[dst handler]|];try discriminate C.
destruct handler;try discriminate C.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) in E;try discriminate E;destruct (lookup_code _ _ _) as [[q [ls sh]]|] in E;try discriminate E.
destruct (clock st=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(q,_)) as [[r|] z] in E;try discriminate E;destruct r;try discriminate E;destruct (negb _) in E;try discriminate E.
destruct dst as [[k name]|];try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
Qed.
Lemma returns_binding_sound {F} key p : returns_binding key p=true -> forall (s t:state 64 F) w ret,
has_word s key w -> evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Proof.
induction p;cbn [returns_binding];intros Check st t w ret K E;try discriminate Check.
- apply Bool.andb_true_iff in Check as [C Tail];apply Bool.andb_true_iff in C as [A Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] u] eqn:First.
+ injection E as -> ->;exfalso;exact (frame_statement_exit _ A _ _ _ First).
+ eapply IHp2;[exact Tail| |exact E];unfold has_word;rewrite (framed_sound _ _ Fr _ _ _ First Logic.I);exact K.
- apply Bool.andb_true_iff in Check as [Diff T].
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) E)
as (vs & pc & ls & sh & val & u & z & _ & _ & _ & Body & _).
eapply IHp;[exact T| |exact Body];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide _) as [Eq|];[subst;match type of Diff with context [bool_decide ?P]=>assert (Yes:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite Yes in Diff end;discriminate|exact K].
- destruct e;try discriminate Check;destruct v;try discriminate Check.
apply bool_decide_spec in Check;subst;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite K in E.
destruct (_<=?_) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition frame_constructor_tail :=
match function_body guestFn_frame_new with DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ tail))=>tail
| _=>panLang.Skip end.
Example frame_constructor_returns_allocation : returns_binding (strlit "e") frame_constructor_tail=true.
Proof. vm_compute;reflexivity. Qed.

Definition frame_record (p:word 64) :=
scratchStart<=w2n p /\ w2n p+280<=scratchEnd /\ aligned 3 p=true.
Lemma records_separate parent child : frame_record parent -> frame_record child ->
w2n child+280<=w2n parent -> separate_child parent child.
Proof.
intros (_ & Hi & _) (_ & Hc & _) Gap i j I J;intro Eq.
assert (i<280 /\ j<280) by (destruct I as [<-|[<-|[<-|[]]]];destruct J as [<-|[<-|[<-|[]]]];split;lia).
change (w2n parent+280<=2965299200) in Hi;change (w2n child+280<=2965299200) in Hc.
apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by (change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma mark_binding_return {F} name global pc ls sh (s t:state 64 F) ptr v :
FLOOKUP (code s) name=Some([],(panLang.Return(Var Global global),One)) ->
FLOOKUP (globals s) global=Some(ValWord ptr) ->
lookup_code (code s) name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s /\ code t=code s /\ v=ValWord ptr.
Proof.
intros Fn G L E;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in E;cbn [evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock] in E;rewrite G in E.
destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
Theorem frame_new_record {F} (s t:state 64 F) fp sp ret :
code s=guest_table ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ frame_record child /\ w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
assert (SM:FLOOKUP guest_table (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (vm_compute;reflexivity).
assert (FM:FLOOKUP guest_table (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (vm_compute;reflexivity).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) E) as
(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & _).
injection Args as <-;rewrite <-C in SM.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Tail) as
(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & _).
injection Args as <-.

rewrite <-C,<-Cu in FM;rewrite <-Gu in Fp.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ FM Fp Look' M') as (Gv & Cv & ->).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Tail') as
(vs & pc'' & ls'' & sh'' & e & z & last'' & Args & Look'' & Alloc & Rest & _).
injection Args as <-.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[|discriminate Look''];injection Look'' as <- <- <-.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & _).
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);change (w2n(scratch_base (n2w 280) sp)+280<=w2n sp) in Room.
exists (scratch_base (n2w 280) sp);split.
- eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|exact Room];split;[lia|split;[lia|]].
unfold scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64) << 3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.


Lemma frame_gas_slot_access {F} (s:state 64 F) parent :
mapped s -> frame_record parent ->
forall i,List.In i [64;72;192] -> memaddrs s (parent+n2w i)%w.
Proof.
intros [_ D] (Low & Hi & Al) i I;rewrite D.
assert (Bounds:i<=192 /\ i mod 8=0) by (destruct I as [<-|[<-|[<-|[]]]];split;vm_compute;congruence).
change (2952790016<=w2n parent) in Low;change (w2n parent+280<=2965299200) in Hi.
apply aligned_iff in Al;change (w2n parent mod 8=0) in Al.
pose proof (frame_slot_offset parent i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n parent+i-sourceBase)/8);split.
- change ((parent+n2w i)%w=(n2w sourceBase+n2w ((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (parent+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.

Definition frame_open_tail:=match function_body guestFn_frame_open with
| Dec _ _ _ (DecCall _ _ _ _ tail)=>tail | _=>panLang.Skip end.
Example checked_open_return:returns_binding (strlit "child") frame_open_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem frame_open_separation {F} (s t:state 64 F) parent fp sp ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=w2n parent ->
frame_record parent -> evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ frame_record child /\ w2n child+280<=w2n sp /\ separate_child parent child.
Proof.
intros C Ev Fp Sp Low Order Live Parent E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & P & Body & _).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in P;rewrite Ev in P;injection P as <-.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Body)
as (vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code] in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
assert (Hi:w2n sp<=scratchEnd) by (destruct Parent as (_ & Cap & _);lia).
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_record entry u fp sp value C Fp Sp Low Order Hi New) as (child & -> & Record & Gap).
exists child;split.
- eapply (returns_binding_sound _ _ checked_open_return);[|exact Tail];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Record|split;[exact Gap|apply records_separate;try assumption;lia]].
Qed.
End Qze5.

Module Qze6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qzd7 Qz63 Qz49.
Import Qze5.
Open Scope N_scope.

(** Declarations and call bindings propagate only the continuation's return.
    A loop may return a value from any iteration. *)
Fixpoint all_returns (test:exp 64->bool) (p:prog 64) :=
match p with
| panLang.Return e=>test e
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>all_returns test b
| If _ a b|Seq a b=>all_returns test a && all_returns test b
| Assign _ _ _|Store _ _|Call (Some(_,None)) _ _|Raise _ _|Skip=>true
| _=>false end.
Definition return_spec {F} (post:panSem.v 64->Prop) (p:prog 64) :=
forall (s t:state 64 F) v,evaluate(p,s)=(Some(panSem.Return v),t) -> post v.
Lemma while_return_spec {F} post g b : @return_spec F post b -> @return_spec F post (While g b).
Proof.
intros Body st;remember (clock st) as fuel;revert st Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [r u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K.
destruct r as [[]|];try discriminate E;
first [exact (IH (clock u) ltac:(lia) u eq_refl t v E)|injection E as -> ->;eapply Body;exact B].
Qed.
Lemma all_returns_sound {F} test post :
(forall e,test e=true -> forall (s:state 64 F) v,eval s e=Some v -> post v) ->
forall p,all_returns test p=true -> @return_spec F post p.
Proof.
intros Good p;induction p;cbn [all_returns];intros Q;try discriminate Q;
try solve [apply while_return_spec,IHp,Q].
all:intros st t ret E.
- rewrite evaluate_eqn in E;discriminate.
- destruct (returned_decl _ _ _ _ _ _ _ E) as (val & u & _ & Body & _);eapply IHp; eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval _ _) in E;try discriminate;destruct (is_valid_value _ _ _ _) in E;discriminate.
- exfalso;exact (frame_statement_exit (Store _ _) eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try discriminate;destruct (negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as [[dest [handler|]]|];try discriminate Q;exfalso;exact (frame_statement_exit (Call (Some(dest,None)) _ _) eq_refl _ _ _ E).
- destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & _ & _ & _ & Body & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (FLOOKUP _ _),(eval st e);try discriminate;destruct (_ && _)%bool;discriminate.
- apply (Good _ Q st);apply returned_expression in E;exact E.
Qed.

Definition zero_middle e :=
match e:exp 64 with panLang.RStruct [_;Const w;_]=>bool_decide(w=n2w 0) | _=>false end.
Theorem intrinsic_state_zero {F} : @return_spec F
(fun v=>exists a b,v=panSem.RStruct [a;ValWord(n2w 0);b]) (function_body guestFn_calculate_intrinsic_cost).
Proof.
eapply (all_returns_sound zero_middle);[|reflexivity].
intros e Q s v E;destruct e;try discriminate Q.
destruct l as [|a l];[discriminate|];destruct l as [|m l];[discriminate|].
destruct m;try discriminate Q.
destruct l as [|b [|c rest]];try discriminate Q.
cbn [zero_middle] in Q;apply bool_decide_spec in Q;subst.
cbn [eval extra.OPT_MMAP] in E;destruct (eval s a),(eval s b);try discriminate;injection E as <-;eauto.
Qed.

Import Qz7f Qz48 Qz58 Qz96 Qz72 Qz52 Qz51.
Definition intrinsic_reads := fold_left read_grant (map strlit
["count_tokens_in_data";"u256_is_zero";"memeq";"calculate_intrinsic_cost"]) no_reads.
Lemma intrinsic_reads_sound {F} : @preserves_call F (strlit "calculate_intrinsic_cost").
Proof.
assert (Env:@read_env F intrinsic_reads) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F))).
apply Env;vm_compute;reflexivity.
Qed.
Lemma optional_guard {F} test g tag arg q (s t:state 64 F) v :
evaluate(Seq (If test (If g (Raise tag arg) Skip) Skip) q,s)=(Some(panSem.Return v),t) ->
evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If test _ _));
cbn [evaluate_body];destruct (eval s test) as [[[x]| | ]|];try discriminate.
destruct (negb _);[|rewrite (evaluate_eqn Skip);auto].
rewrite (evaluate_eqn (If g _ _));cbn [evaluate_body];destruct (eval s g) as [[[y]| | ]|];try discriminate.
destruct (negb _);[|rewrite (evaluate_eqn Skip);auto].
rewrite (evaluate_eqn (Raise _ _));cbn [evaluate_body];destruct (FLOOKUP _ _),(eval s arg);try discriminate;destruct (_ && _)%bool;discriminate.
Qed.

Definition intrinsic_tuple (regular floor:word 64) :=
panSem.RStruct [ValWord regular;ValWord(n2w 0);ValWord floor].
Theorem validate_gas_terms {F} (s t:state 64 F) ret :
code s=guest_table ->
evaluate(function_body guestFn_validate_transaction,s)=(Some(panSem.Return ret),t) ->
exists gas regular floor,
eval s (panLang.Load One (increment (strlit "tx") (n2w 144)))=Some(ValWord gas) /\
ret=intrinsic_tuple regular floor /\ w2n gas<=4294967295 /\
w2n regular<=N.min (w2n gas) 16777216 /\ w2n floor<=N.min (w2n gas) 16777216.
Proof.
intros C E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & p & ls & sh & ic & z & last & _ & L & Call & Body & _).
assert (D:FLOOKUP guest_table (strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(function_body guestFn_calculate_intrinsic_cost,Comb[One;One;One])))
by (vm_compute;reflexivity).
rewrite C in L;pose proof (intrinsic_reads_sound _ _ _ _ L (set_locals ls (dec_clock s)) _ _ C Call) as Frame;
unfold memory_globals in Frame;injection Frame as M _.
pose proof (proj1 (evaluate_invariants _ _ _ _ Call)) as Dom.
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (intrinsic_state_zero _ _ _ Call) as (a & b & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (gv & last1 & Read & Guards & _).
destruct (after_raise_guard _ _ _ _ _ _ _ Guards) as (Gas & I).
destruct (after_raise_guard _ _ _ _ _ _ _ I) as (Intrinsic & J).
destruct (after_raise_guard _ _ _ _ _ _ _ J) as (Floor & K).
apply optional_guard in K.
destruct (after_raise_guard _ _ _ _ _ _ _ K) as (LimitI & K1).
destruct (after_raise_guard _ _ _ _ _ _ _ K1) as (LimitF & K2).
destruct (cmp_lower_false _ _ _ Gas) as (maxgas & gas & [= <-] & G & Bg).
destruct (cmp_lower_false _ _ _ LimitI) as (mi & regular & [= <-] & Reg & Br).
destruct (cmp_lower_false _ _ _ LimitF) as (mf & floor & [= <-] & Fl & Bf).
cbn [eval set_var set_locals locals] in G,Reg,Fl;rewrite !FLOOKUP_UPDATE in G,Reg,Fl.
injection G as ->;injection Reg as ->;injection Fl as ->.
destruct (cmp_lower_false _ _ _ Intrinsic) as (g1 & sum & G1 & Sum & SI).
destruct (cmp_lower_false _ _ _ Floor) as (g2 & fl & G2 & F2 & FI).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G1,Sum,G2,F2;
rewrite !FLOOKUP_UPDATE in G1,Sum,G2,F2;injection G1 as <-;injection G2 as <-;injection F2 as <-.
change (Some(ValWord(regular+(n2w 0+n2w 0))%w)=Some(ValWord sum)) in Sum.
rewrite !(proj1 WORD_ADD_0) in Sum;injection Sum as <-.
destruct (returned_decl _ _ _ _ _ _ _ K2) as (nonce & u & _ & N & _).
destruct (returned_bind_state _ _ _ _ _ _ _ _ N) as (vs & pc & lc & rt & fits & uz & endst & _ & _ & _ & Checks & _).
destruct (after_raise_guard _ _ _ _ _ _ _ Checks) as (_ & N1).
destruct (after_raise_guard _ _ _ _ _ _ _ N1) as (_ & End).
apply returned_expression in End;cbn [eval locals set_var set_locals] in End;rewrite !FLOOKUP_UPDATE in End;injection End as <-.
exists gas,regular,floor;split.
{ unfold increment;cbn [eval extra.OPT_MMAP set_var set_locals locals memory memaddrs structs mem_load mem_load_f is_wf_shape] in Read|-*.
rewrite FLOOKUP_UPDATE in Read;change (memaddrs z=memaddrs s) in Dom;rewrite Dom,M in Read;exact Read. }
change (w2n gas<=4294967295) in Bg;change (w2n regular<=16777216) in Br;change (w2n floor<=16777216) in Bf.
split;[reflexivity|lia].
Qed.
End Qze6.

Module Qze7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz83 Qz87 Qze Qz86 Qz1 Qz49 Qz8c Qze6 Qz6f Qz4b Qz3 Qz5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b.
Definition copy_limit:N:=inputEnd-(inputStart+16).
Lemma copy_edge_unmapped:~sharedDomain(n2w inputEnd).
Proof. intros [_ [A|B]];change(1073741824<=1207959552<1207959552) in A || change(2688614400<=1207959552<outputEnd) in B;lia. Qed.
Lemma copy_at_edge_fails {F} (s t:state 64 F):
sh_memaddrs s=sharedDomain ->has_word s(strlit "i")(n2w copy_limit) ->
evaluate(copy_step,s)<>(None,t).
Proof.
intros Domain I E;destruct(seq_done _ _ _ _ E) as (u & Read & _).
rewrite evaluate_eqn in Read;cbn [evaluate_body eval extra.OPT_MMAP lookup_kvar] in Read;rewrite I in Read.
destruct(FLOOKUP(locals s)(strlit "w")) as [[[w]| |]|];try discriminate Read.
change(sh_mem_load Local(strlit "w")(n2w inputEnd) 0 s=(None,u)) in Read.
unfold sh_mem_load in Read;cbn [N.eqb] in Read;destruct(classical_dec _) as [In|];[|discriminate Read].
apply copy_edge_unmapped;rewrite <-Domain;exact In.
Qed.
Theorem completed_copy_fits {F} (s t:state 64 F) len:
sh_memaddrs s=sharedDomain ->has_word s(strlit "len")len ->has_word s(strlit "i")(n2w 0) ->
evaluate(While copy_guard copy_step,s)=(None,t) ->w2n len<=copy_limit.
Proof.
intros D L I Run;destruct(N.le_gt_cases (w2n len) copy_limit) as [Fit|Big];[exact Fit|exfalso].
assert(Impossible:forall fuel k (a b:state 64 F),clock a=fuel ->k mod 8=0 ->k<=copy_limit ->
sh_memaddrs a=sharedDomain ->has_word a(strlit "len")len ->has_word a(strlit "i")(n2w k) ->
evaluate(While copy_guard copy_step,a)<>(None,b)).
{ intro fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros k a b <- Al Range Dom Len Id Loop.
assert(Small:k<dimword 64) by (change(k<=134217712) in Range;change(k<18446744073709551616);lia).
assert(Lw:has_word a(strlit "len")(n2w(w2n len))) by (rewrite n2w_w2n;exact Len).
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate,
(copy_guard_test _ _ _ Id Lw Small (w2n_lt len)) in Loop.
destruct(N.ltb_spec k (w2n len));[|lia];change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Loop.
destruct(clock a=?0) eqn:F0;[discriminate Loop|apply N.eqb_neq in F0].
destruct(evaluate(copy_step,dec_clock a)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Loop;[exact(copy_step_no_break _ _ Step)|].
pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock a) _ Id) as P;rewrite Step in P;exact P.
- destruct(N.eq_dec k copy_limit) as [->|Ne];[exact(copy_at_edge_fails (dec_clock a) mid Dom Id Step)|].
pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock a) _ Id) as Next.
pose proof(counter_effect_sound (strlit "len") copy_step 0 eq_refl (dec_clock a) _ Len) as Same.
rewrite Step,word_add_n2w in Next;rewrite Step,(proj1 WORD_ADD_0) in Same.
pose proof(evaluate_clock _ _ _ _ Step) as Fuel;cbn [dec_clock set_clock clock] in Fuel.
destruct(evaluate_invariants _ _ _ _ Step) as (_ & Sh & _).
refine(IH (clock mid) ltac:(lia) (k+8) mid b eq_refl ltac:(lia) _ (eq_trans Sh Dom) Same Next Loop).
change(k<=134217712) in Range;change(k<>134217712) in Ne;change(k+8<=134217712);lia. }
exact(Impossible (clock s) 0 s t eq_refl eq_refl (N.le_0_l _) D L I Run).
Qed.
End Qze7.

Module Qze8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qze7 Qz83 Qz87 Qze Qz86 Qz1 Qz49 Qz8c Qze6 Qz6f Qz4b Qz3 Qz5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma shared_read_no_return {F} vk key e (s t:state 64 F) ret:
evaluate(ShMemLoad OpW vk key e,s)<>(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s e) as [[[addr]| |]|];try discriminate.
destruct(lookup_kvar vk key s) as [[[w]| |]|];try discriminate.
unfold sh_mem_load;cbn [nb_op N.eqb];destruct(classical_dec _);[destruct(call_FFI _ _ _ _)|];discriminate.
Qed.
Lemma copy_step_no_return {F} (s t:state 64 F) ret:evaluate(copy_step,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;destruct(seq_return_after _ _ s t ret (shared_read_no_return _ _ _) E) as (z & _ & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(ordinary_code_sound p eq_refl z t _ Tail) end.
Qed.
Definition guest_input_length (input:InputBlob):=w2n(n2w(LENGTH input):word64).
Lemma input_tail_result input base (s t:state 64 HostMemory) ret:
aligned 3 base=true ->
has_word s(strlit "len")(n2w(LENGTH input)) ->has_word s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\guest_input_length input<=copy_limit /\ copied_input_words t base input (guest_input_length input).
Proof.
intros Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (i & ti & [= <-] & Ei & ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei) as (w & tw & [= <-] & Ew & ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(No:@return_spec HostMemory (fun _=>False) (While copy_guard copy_step)) by (apply while_return_spec;exact copy_step_no_return).
destruct(seq_return_after (While copy_guard copy_step) copy_ret entry tw ret No Ew) as (z & Loop & End).
assert(I:has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "w")(n2w 0) /\
has_word entry(strlit "len")(n2w(LENGTH input)) /\has_word entry(strlit "p")base).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as (I & W & L & P).
pose proof(completed_copy_fits entry z _ Domain L I Loop) as Fit.
assert(Cap:inputStart+16+guest_input_length input<=inputEnd) by (change(guest_input_length input<=134217712) in Fit;change(1073741840+guest_input_length input<=1207959552);lia).
assert(Length:has_word entry(strlit "len")(n2w(guest_input_length input))) by (unfold guest_input_length;rewrite n2w_w2n;exact L).
destruct(completed_copy_state input base _ entry z Al Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain ltac:(intros j _ J;lia) Loop) as (Pz & Lz & Copy).
rewrite evaluate_eqn in End;cbn [evaluate_body copy_ret copy_tail blob function_body guestFn_input_blob body eval extra.OPT_MMAP] in End.
unfold guest_input_length in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn [option.OPTION_BIND Basics.compose] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;assumption].
Qed.
Lemma alloc_return_ffi {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return ret),t) ->panSem.ffi t=panSem.ffi s.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E) as (p & u & _ & A & ->).
apply after_trap_guard in A;[destruct A as [_ D]|exact C].
destruct(returned_decl _ _ _ _ _ _ _ D) as (q & last & _ & B & ->).
apply after_trap_guard in B;[destruct B as [_ End]|exact C].
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate in End.
rewrite(evaluate_eqn(Assign _ _ _)) in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;[|discriminate End].
destruct(is_valid_value _ _ _ _) in End;[|discriminate End];rewrite evaluate_eqn in End;cbn [evaluate_body] in End.
destruct(eval _ _) in End;[|discriminate End];destruct(_<=?_) in End;[injection End as _ <-;reflexivity|discriminate End].
Qed.

Lemma length_domain:sharedDomain(n2w(inputStart+8)).
Proof. split;[reflexivity|left;change(1073741824<=1073741832<1207959552);lia]. Qed.
Theorem returned_input_blob input base (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\ guest_input_length input<=copy_limit /\ copied_input_words t base input (guest_input_length input).
Proof.
intros C Hp Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a) in * end.
destruct(seq_return_after _ _ start fin ret (shared_read_no_return _ _ _) Main) as (u & LengthRead & Guard).
assert(D:sh_memaddrs start (n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn [evaluate_body eval lookup_kvar] in LengthRead.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,u)) in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a) in * end.
apply after_trap_guard in Guard;[destruct Guard as [_ Bind]|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:has_word after(strlit "len")(n2w(LENGTH input))) by (unfold after,has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval after _ _ (n2w 8) Len) in Args;injection Args as <-.
unfold lookup_code in L;rewrite (C:code after=guest_table),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Narg:has_word entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w) by (unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & _ & _ & -> & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
pose proof(alloc_return_ffi entry mid _ C Run) as Ffi.
destruct(evaluate_invariants _ _ _ _ Run) as (_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a) in * end.
refine(input_tail_result input base cont last ret Align _ _ _ _ _ Tail).
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont) with (sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.

Import Qz84 Qz82.
Corollary returned_input_bytes input base (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
aligned 3 base=true ->be s=false ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(blob,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\input_window t base input 0 (guest_input_length input).
Proof.
intros C Hp Al BE Oracle Host Dom Run;destruct(returned_input_blob input base s t ret C Hp Al Oracle Host Dom Run) as (Result & Size & Words).
assert(Cap:inputStart+16+guest_input_length input<=inputEnd) by (change(guest_input_length input<=134217712) in Size;change(1073741840+guest_input_length input<=1207959552);lia).
destruct(evaluate_invariants _ _ _ _ Run) as (_ & _ & Endian & _).
pose proof(copied_words_cover_input t base input _ Words (eq_trans Endian BE) Cap) as Bytes.
split;[exact Result|intros k K;rewrite Bytes by exact K;apply host_input_byte_at;lia].
Qed.
End Qze8.

Module Qze9.
(** Direct target budgeting for an already certified ROM. The existing
    certificate supplies the matching outcome. The additional proof only
    has to exclude timeout at the proposed target budget. *)
Import Base.
Import list_to_set.
Import pred_set.
Import ffi.
Import asmProps.
Import targetSem targetProps.
Import ReducedTypes Configuration.
Import GasLimit.
Import NatE SubmissionModel Challenge SourceSemantics Observations.
Open Scope N_scope.

Definition timed_out {F} sub (io : ffi_state F) k ms :=
fst (evaluate (machineConfig sub) io k ms) = TimeOut.

Definition with_budget (sub : Submission) (k : N) :=
Build_Submission (code sub) (finite k) (anchorPc sub) (names sub) (first sub) (extra sub).

Theorem finite_of_target_budget sub k :
Certificate sub infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
~ timed_out sub (sourceFfi input) k (initialState sub input)) ->
Certificate (with_budget sub k) (finite k).
Proof.
intros [_ A H] bounded. constructor.
- reflexivity.
- destruct A; constructor; assumption.
- intros input gas out events src cov.
destruct (H input gas out events src cov)
as [n [_ [r [post [io [run obs]]]]]].
exists k. split; [apply N.le_refl|]. exists r,post,io. split; [|exact obs].
change (evaluate (machineConfig sub) (sourceFfi input) k (initialState sub input) = (Halt r,(post,io))).
destruct (N.le_ge_cases n k) as [L|L].
+ eapply evaluate_clock_le; [exact run|discriminate|exact L].
+ specialize (bounded input gas out events src cov). unfold timed_out in bounded.
destruct (evaluate (machineConfig sub) (sourceFfi input) k (initialState sub input))
as [r0 [s0 io0]] eqn:E; cbn [fst] in bounded.
pose proof (evaluate_clock_le _ _ _ _ _ _ _ _ E bounded L) as same.
congruence.
Qed.

Definition ordinary_pc sub ms :=
(get_pc riscvTarget ms) IN
(prog_addresses (machineConfig sub) DIFF set (ffi_entry_pcs (machineConfig sub))).

(** Every surviving ordinary instruction uses one target tick. If any
    evaluator validity check fails, the result is Error, eliminating that
    path from a proof by contradiction starting with TimeOut. *)
Lemma ordinary_timeout_step {F} sub (io : ffi_state F) k ms :
ordinary_pc sub ms ->
timed_out sub io (N.succ k) ms -> timed_out sub io k (riscvNext ms).
Proof.
intros pc_ok. unfold timed_out. rewrite (evaluate_eqn _ _ (N.succ k)).
assert (Z : (N.succ k =? 0) = false) by (apply N.eqb_neq; lia). rewrite Z.
replace (N.succ k - 1) with k by lia. unfold evaluate_body.
destruct (classical_dec _) as [P|P]; [|contradiction].
destruct (classical_dec _); [|discriminate].
cbn [apply_oracle]. destruct (classical_dec _); [|discriminate].
exact (fun x => x).
Qed.

Lemma timeout_downward {F} sub (io : ffi_state F) k n ms :
k <= n -> timed_out sub io n ms -> timed_out sub io k ms.
Proof.
unfold timed_out. intros L T.
destruct (evaluate (machineConfig sub) io k ms) as [r [s f]] eqn:E; cbn [fst].
destruct r; try reflexivity;
rewrite (evaluate_clock_le _ _ _ _ _ _ _ _ E ltac:(discriminate) L) in T;
discriminate.
Qed.

(** The final state is computed by the actual reduced target step. The
    length counts dynamic dispatches, including taken branches. *)
Fixpoint ordinary_steps sub (count : nat) ms : Prop * riscv_state :=
match count with
| O => (True,ms)
| S n => let (valid,last) := ordinary_steps sub n (riscvNext ms) in
(ordinary_pc sub ms /\ valid,last)
end.

Lemma ordinary_steps_timeout {F} sub (io : ffi_state F) n ms k :
fst (ordinary_steps sub n ms) ->
timed_out sub io (N.of_nat n + k) ms ->
timed_out sub io k (snd (ordinary_steps sub n ms)).
Proof.
revert ms. induction n as [|n IH]; intros ms; [exact (fun _ x => x)|].
cbn [ordinary_steps]. specialize (IH (riscvNext ms)).
destruct (ordinary_steps sub n (riscvNext ms)) as [P last].
intros [first rest] T. apply IH; [exact rest|].
apply ordinary_timeout_step; [exact first|].
rewrite Nat2N.inj_succ, N.add_succ_l in T. exact T.
Qed.

Import panLang.
Import panSem.

(** A source phrase carries a budget in target evaluator steps. Entry and
    exit relations identify its compiled program points and live values.
    The target FFI state is threaded separately from the source FFI. *)
Section WeightedSource.
Context {F G : Type} (sub : Submission).
Local Abbreviation boundary := (state 64 F -> ffi_state G -> riscv_state -> Prop).

Definition compiled_budget (p : prog 64) (entry : boundary)
(exit : option (panSem.result 64) -> boundary) (weight : N) : Prop :=
forall s io ms, entry s io ms ->
let (r,t) := panSem.evaluate (p,s) in
r <> Some panSem.TimeOut -> forall k, timed_out sub io (weight+k) ms ->
exists io2 ms2, exit r t io2 ms2 /\ timed_out sub io2 k ms2.

(** Connect a native straight-line path to a source phrase by proving its
    entry/exit relation. Its weight is the path length in target steps. *)
Lemma compiled_ordinary_path p (entry : boundary) (exit : option (panSem.result 64) -> boundary) count :
(forall s io ms, entry s io ms ->
let (r,t) := panSem.evaluate (p,s) in
r <> Some panSem.TimeOut -> fst (ordinary_steps sub count ms) /\
exit r t io (snd (ordinary_steps sub count ms))) ->
compiled_budget p entry exit (N.of_nat count).
Proof.
intros H s io ms E. specialize (H s io ms E).
destruct (panSem.evaluate (p,s)) as [r t]. intro complete. destruct (H complete) as [path post].
intros k T. eexists; eexists; split; [exact post|].
exact (ordinary_steps_timeout sub io count ms k path T).
Qed.

(** The sum is conservative for early exits. Both component weights are
    already in RISC-V steps, independent of the source evaluation clock. *)
Theorem compiled_seq p q entry middle exit x y :
compiled_budget p entry (fun r => match r with
| None => middle | Some _ => exit r end) x ->
compiled_budget q middle exit y ->
compiled_budget (Seq p q) entry exit (x+y).
Proof.
intros P Q s io ms E. rewrite evaluate_eqn; cbn [evaluate_body].
rewrite fix_clock_evaluate. specialize (P s io ms E).
destruct (panSem.evaluate (p,s)) as [[r|] t].
- intros complete k T. rewrite <- N.add_assoc in T.
destruct (P complete _ T) as [io2 [ms2 [R T2]]].
exists io2,ms2. split; [exact R|eapply timeout_downward; [|exact T2]; lia].
- destruct (panSem.evaluate (q,t)) as [r u] eqn:Run. intros complete k T.
rewrite <- N.add_assoc in T. destruct (P ltac:(discriminate) _ T) as [io2 [ms2 [M T2]]].
specialize (Q t io2 ms2 M). rewrite Run in Q. exact (Q complete k T2).
Qed.
(** The test can have its own native dispatch cost. Its simulation
    establishes the entry relation of the branch chosen by Pancake. *)
Theorem compiled_if guard p q (entry yes no : boundary) exit dispatch x y :
(forall s io ms, entry s io ms ->
exists w, panSem.eval s guard = Some (Val (Word w)) /\
forall k, timed_out sub io (dispatch+k) ms ->
exists io2 ms2,
(if negb (bool_decide (w = words.n2w 0)) then yes else no) s io2 ms2 /\
timed_out sub io2 k ms2) ->
compiled_budget p yes exit x -> compiled_budget q no exit y ->
compiled_budget (If guard p q) entry exit (dispatch + N.max x y).
Proof.
intros route P Q s io ms E. destruct (route s io ms E) as [w [guard_value jump]].
rewrite panSem.evaluate_eqn; cbn [panSem.evaluate_body]; rewrite guard_value.
destruct (negb (bool_decide (w = words.n2w 0)));
[destruct (panSem.evaluate (p,s)) as [r t] eqn:R |
destruct (panSem.evaluate (q,s)) as [r t] eqn:R];
intros complete k T; rewrite <- N.add_assoc in T;
destruct (jump _ T) as [io2 [ms2 [at_branch T2]]].
- specialize (P s io2 ms2 at_branch). rewrite R in P.
apply (P complete k). eapply timeout_downward; [|exact T2]; lia.
- specialize (Q s io2 ms2 at_branch). rewrite R in Q.
apply (Q complete k). eapply timeout_downward; [|exact T2]; lia.
Qed.
End WeightedSource.

(** A loop summary in target-step units. At each visit to the header the
    proof may charge a bounded block and either reach the source exit or
    exhibit a smaller rank. Rank can measure bytes remaining, rounds, or
    another source quantity related to machine registers at the header. *)
Section RankedBlock.
Context {G : Type} (sub : Submission).
Variable header : nat -> ffi_state G -> riscv_state -> Prop.
Variable done_at : ffi_state G -> riscv_state -> Prop.
Variable weight : N.



End RankedBlock.

Section SourcePrices.
Context {F G : Type} (sub : Submission).
Local Abbreviation boundary := (state 64 F -> ffi_state G -> riscv_state -> Prop).

(** A price is attached to a particular source occurrence through its
    entry/exit relations. The same operation can therefore have different
    prices at different program points after allocation or optimization. *)
Record phrase_price (p : prog 64) (entry : boundary)
(exit : option (panSem.result 64) -> boundary) : Type := {
target_ticks : N;
price_sound : compiled_budget sub p entry exit target_ticks
}.
Arguments target_ticks {p entry exit} _.
Arguments price_sound {p entry exit} _.

Definition sequence_price p q entry middle exit
(first : phrase_price p entry (fun r => match r with
| None => middle | Some _ => exit r end))
(second : phrase_price q middle exit) : phrase_price (Seq p q) entry exit :=
{| target_ticks := target_ticks first + target_ticks second;
price_sound := compiled_seq sub p q entry middle exit _ _
(price_sound first) (price_sound second) |}.

Definition branch_price guard p q (entry yes no : boundary) exit dispatch
(route : forall s io ms, entry s io ms ->
exists w, panSem.eval s guard = Some (Val (Word w)) /\
forall k, timed_out sub io (dispatch+k) ms ->
exists io2 ms2,
(if negb (bool_decide (w = words.n2w 0)) then yes else no) s io2 ms2 /\
timed_out sub io2 k ms2)
(left : phrase_price p yes exit) (right : phrase_price q no exit) :
phrase_price (If guard p q) entry exit :=
{| target_ticks := dispatch + N.max (target_ticks left) (target_ticks right);
price_sound := compiled_if sub guard p q entry yes no exit dispatch _ _
route (price_sound left) (price_sound right) |}.
Definition straight_line_price p (entry : boundary) (exit : option (panSem.result 64) -> boundary) count
(path : forall s io ms, entry s io ms ->
let (r,t) := panSem.evaluate (p,s) in
r <> Some panSem.TimeOut -> fst (ordinary_steps sub count ms) /\
exit r t io (snd (ordinary_steps sub count ms))) :
phrase_price p entry exit :=
{| target_ticks := N.of_nat count;
price_sound := compiled_ordinary_path sub p entry exit count path |}.

(** Removing a source Skip that has identical entry and exit locations
    yields a zero-cost leaf in the calculator. *)
Definition skip_price (entry : boundary) :
phrase_price panLang.Skip entry (fun _ => entry).
Proof.
refine (straight_line_price panLang.Skip entry _ O _).
intros s io ms E. rewrite panSem.evaluate_eqn.
cbn [panSem.evaluate_body ordinary_steps fst snd]. auto.
Defined.
End SourcePrices.
End Qze9.

Module Qzea.
(** Generic encoded-path simulation over the original reduced carrier.
    Interference is arbitrary subject to the original reduced projection;
    every executed step obtains its support from the existing path witness. *)
Import Base.
Import Lia.
Import arithmetic.
Import words.
Import list.
Import pred_set.
Import asm asmSem asmProps.

Import riscv_targetProof.
Import ReducedTypes Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderStep.
Open Scope N_scope.

Import ReducedEncoderPaths.

Definition priced_encoding (s1 : asm_state 64) (i : asm.asm 64)
(s2 : asm_state 64) (s : ReducedTypes.riscv_state) : Prop :=
exists n, n+1 <= LENGTH (riscv_target.riscv_ast i) /\ forall env,
interference_ok env (proj Configuration.riscvTarget s1.(mem_domain)) ->
let pcs := all_pcs (LENGTH (encode (config Configuration.riscvTarget) i)) s1.(pc) in
asserts n (fun k s => env (n-k) (next Configuration.riscvTarget s)) s
(fun s' => state_ok Configuration.riscvTarget s' /\
(forall pc0, pc0 IN pcs 0 ->
get_byte Configuration.riscvTarget s' pc0 = get_byte Configuration.riscvTarget s pc0) /\
get_pc Configuration.riscvTarget s' IN pcs (code_alignment (config Configuration.riscvTarget)))
(fun s' => target_state_rel Configuration.riscvTarget s2 s') /\
asserts2 (n+1) (fun k => env (n+1-k)) (next Configuration.riscvTarget) s
(fun s1' s2' => forall x, x NOTIN s1.(mem_domain) ->
get_byte Configuration.riscvTarget s1' x = get_byte Configuration.riscvTarget s2' x).

Theorem priced_sim s1 i s2 s (instructions : list riscv.instruction) :
asm_step riscv_target.riscv_config s1 i s2 ->
target_state_rel Configuration.riscvTarget s1 s -> LENGTH instructions <= LENGTH (riscv_target.riscv_ast i) -> instructions <> [] ->
run_ok s1.(mem_domain) (A0_of s1 (embedriscv_state s)) instructions (PA_of s1 i) ->
QA_of s2 (arun (A0_of s1 (embedriscv_state s)) instructions) ->
priced_encoding s1 i s2 s.
Proof.
intros Hstep Hrel Hbound Hne Hrun HQA.
pose proof Hstep as (Hb & _ & _ & _ & Hasm & _ & _).
pose proof (proj1 (asm_relation_embedding s1 s) Hrel) as Hfullrel.
assert (Hr0 : rv_rel s1.(mem_domain) (embedriscv_state s) (A0_of s1 (embedriscv_state s))).
{ destruct Hfullrel as (Hok & Hpc & Hm & _).
split; [exact Hok|split; [reflexivity|split; [exact Hpc|]]].
intros a Ha; apply Hm; exact Ha. }
assert (Hdom : s2.(mem_domain) = s1.(mem_domain)) by (rewrite <- Hasm; apply asm_consts).
unfold priced_encoding; exists (LENGTH instructions-1); split.
{ destruct instructions; [congruence|cbn [LENGTH] in *; lia]. }
intros env Henv; cbv zeta.
unfold Configuration.riscvTarget in *; cbn [config next get_byte state_ok get_pc proj] in *.
split.
- refine (reduced_path_asserts s1.(mem_domain) env Henv _ _ (PA_of s1 i) (QA_of s2)
_ _ instructions s (A0_of s1 (embedriscv_state s)) _ Hne Hr0 Hrun HQA).
+ intros s' A' (Hok & Hg & Hpc & Hm) (HmA & HpcA); cbv beta.
change (forall a, a IN s1.(mem_domain) ->
ReducedTypes.riscv_state_MEM8 s' a = amem A' a) in Hm.
change (ReducedTypes.riscv_state_c_PC s' (ReducedTypes.riscv_state_procID s') = apc A') in Hpc.
split; [rewrite <- validity_embedding; exact Hok|split].
* intros pc0 Hpc0; assert (Hd : pc0 IN s1.(mem_domain)).
{ apply (bytes_in_memory_all_pcs _ _ 0 _ _ Hb); exact Hpc0. }
rewrite Hm by exact Hd; rewrite HmA.
destruct Hrel as (_ & _ & Hm0 & _); symmetry; apply Hm0; exact Hd.
* rewrite Hpc; exact HpcA.
+ intros s' A' (Hok & Hg & Hpc & Hm) (HpcA & HmA & HrA).
apply (proj2 (asm_relation_embedding s2 s')).
unfold target_state_rel.
cbn [riscv_target.riscv_target config next get_byte state_ok get_pc get_reg get_fp_reg proj
reg_count avoid_regs fp_reg_count riscv_target.riscv_config]; cbv beta.
split; [exact Hok|split; [rewrite Hpc; exact HpcA|split; [|split]]].
* intros ad Had; cbn.
change (forall a, a IN s1.(mem_domain) ->
ReducedTypes.riscv_state_MEM8 s' a = amem A' a) in Hm.
rewrite Hm by (rewrite <- Hdom; exact Had); apply HmA; exact Had.
* intros r (Hr & Hav); cbn in Hr,Hav |- *; unfold gregs in Hg.
change (ReducedTypes.riscv_state_c_gpr s' (ReducedTypes.riscv_state_procID s') = aregs A') in Hg.
rewrite Hg; apply HrA; assumption.
* intros r Hr; cbn in Hr; lia.
- replace (LENGTH instructions-1+1) with (LENGTH instructions)
by (destruct instructions; [congruence|cbn [LENGTH]; lia]).
refine (reduced_path_asserts2 s1.(mem_domain) env Henv instructions s
(A0_of s1 (embedriscv_state s)) _ Hr0 _).
apply run_ok_ok2 with (PA_of s1 i); exact Hrun.
Qed.
End Qzea.

Module Qzeb.
(** Assembly path proofs adapted from pinned Galette riscv_targetProof,
    commit6eab85e03c934eae714ecf5eb02061b55f2843c1, onto reduced enc_sim. *)
Import Base.
Import arithmetic.
Import bit.
Import words bitstring alignment.
Import fcp_defs.

Import integer_word.
Import list.
Import pred_set.
Import combin.
Import option.

Import misc.
Import asm asmSem asmProps.
Import riscv.
Import riscv_step.
Import riscv_target.
Open Scope N_scope.
Import riscv_targetProof.
Import Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderPaths.
Import ReducedEncoderCases.
Import Qzea.

(** Costed versions of the pinned reduced encoder cases. Each path supplies
    an upper bound on its dynamic length, including short conditional paths. *)
Lemma priced_alu s1 ii s2 ms l :
asm_step riscv_config s1 (Inst ii) s2 -> target_state_rel riscv_target s1 ms ->
riscv_ast (Inst ii) = l -> l <> [] -> forallb is_alu l = true ->
s2.(mem) = s1.(mem) ->
(forall r, r < 32 -> r <> 0 -> r <> 2 -> r <> 3 -> r <> 4 -> r <> 31 ->
aregs (arun (A0_of s1 ms) l) (n2w r) = s2.(regs) r) ->
priced_encoding s1 (Inst ii) s2 ms.
Proof.
intros Hs Hr Hl Hne Hall Hm Hregs. unfold A0_of in *.
destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & _ & Hasm & _).
pose proof Hs as (Hb & _).
destruct (alu_run s1 (Inst ii) s1.(mem_domain) l (A0_of s1 ms) Hal Hl Hne Hall Hb eq_refl eq_refl)
as (Hrun & Hpc & Hmem).
unfold A0_of in Hpc,Hmem,Hrun.
unfold A0_of in *.
apply (priced_sim s1 (Inst ii) s2 ms l Hs Hr ltac:(rewrite Hl; reflexivity) Hne Hrun).
split; [|split].
- rewrite Hpc, <- Hasm. reflexivity.
- intros a Ha. rewrite Hmem, Hm. reflexivity.
- intros r Hr0 Hav. apply avoid_iff in Hav as (H0 & H2 & H3 & H4 & H31). apply Hregs; assumption.
Qed.

Lemma priced_skip s1 s2 ms :
asm_step riscv_config s1 (Inst asm.Skip) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst asm.Skip) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
apply priced_alu with [ArithI (ADDI (n2w 0, n2w 0, n2w 0))]; [exact Hs|exact Hr|reflexivity|discriminate|reflexivity| |].
- rewrite <- Hasm. reflexivity.
- intros r H0 H1 H2 H3 H4 H5. rewrite <- Hasm. cbn [arun aexec aregs A0_of riscv_targetProof.A0_of]. regs_simp.
apply Hg; assumption.
Qed.

Lemma priced_binop_reg s1 s2 ms b r1 r2 r3 :
asm_step riscv_config s1 (Inst (Arith (Binop b r1 r2 (Reg r3)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (Binop b r1 r2 (Reg r3)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok reg_imm_ok two_reg_arith riscv_config implb] in Hok. and_facts Hok.
apply priced_alu with [ArithR (riscv_bop_r b (n2w r1, n2w r2, n2w r3))]; [exact Hs|exact Hr|destruct b; reflexivity|discriminate| | |].
- destruct b; reflexivity.
- rewrite <- Hasm. destruct b; reflexivity.
- intros r H0 H1 H2 H3 H4 H5. rewrite <- Hasm.
destruct b; cbn [arun aexec aregs A0_of riscv_targetProof.A0_of riscv_bop_r asmSem.asm inst arith_upd binop_upd upd_reg upd_pc set_regs
set_pc regs read_reg reg_imm]; regs_simp; fin_regs Hg.
Qed.

Lemma priced_binop_imm s1 s2 ms b r1 r2 w :
asm_step riscv_config s1 (Inst (Arith (Binop b r1 r2 (Imm w)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (Binop b r1 r2 (Imm w)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok two_reg_arith riscv_config implb] in Hok.
apply Bool.andb_true_iff in Hok as [Hok Himm]. and_facts Hok. apply imm_ok_range in Himm.
destruct b; match type of Himm with context [bool_decide ?P] =>
let v := eval vm_compute in (bool_decide P) in change (bool_decide P) with v in Himm end; cbv iota in Himm.
1,3,4,5: match goal with |- priced_encoding _ (Inst (Arith (Binop ?b _ _ _))) _ _ =>
apply priced_alu with [ArithI (riscv_bop_i b (n2w r1, n2w r2, w2w w))] end;
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|];
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm;
cbn [arun aexec aregs A0_of riscv_targetProof.A0_of riscv_bop_i asmSem.asm inst arith_upd binop_upd upd_reg upd_pc set_regs
set_pc regs read_reg reg_imm]; regs_simp; rewrite imm12_id by exact Himm; fin_regs Hg.
apply priced_alu with [ArithI (ADDI (n2w r1, n2w r2, word_2comp (w2w w)))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm.
cbn [arun aexec aregs A0_of riscv_targetProof.A0_of asmSem.asm inst arith_upd binop_upd upd_reg upd_pc set_regs
set_pc regs read_reg reg_imm]; regs_simp. rewrite imm12_neg by exact Himm. fin_regs Hg.
Qed.

Lemma priced_shift_imm s1 s2 ms sh r1 r2 w :
asm_step riscv_config s1 (Inst (Arith (asm.Shift sh r1 r2 (Imm w)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (asm.Shift sh r1 r2 (Imm w)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok two_reg_arith riscv_config implb] in Hok.
apply Bool.andb_true_iff in Hok as [Hok Himm]. apply Bool.andb_true_iff in Himm as [Hz Hw].
apply N.ltb_lt in Hw. change (dimindex 64) with 64 in Hw. and_facts Hok.
destruct sh.
1-3: match goal with |- priced_encoding _ (Inst (Arith (asm.Shift ?sh _ _ _))) _ _ =>
apply priced_alu with [Shift (riscv_sh sh (n2w r1, n2w r2, n2w (w2n w)))] end;
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|];
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp; rewrite w2n_n2w6 by exact Hw; fin_regs Hg.
assert (Hw0 : w2n w <> 0).
{ intros E. apply lemmas.w2n_eq_0 in E. subst w. cbn in Hz. discriminate Hz. }
apply priced_alu with [Shift (SRLI (temp_reg, n2w r2, n2w (w2n w)));
Shift (SLLI (n2w r1, n2w r2, n2w (64 - w2n w)));
ArithR (OR (n2w r1, n2w r1, temp_reg))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp.
rewrite !w2n_n2w6 by lia. fin_regs Hg.
apply ror_thm. lia.
Qed.

Lemma priced_shift_reg s1 s2 ms sh r1 r2 r3 :
asm_step riscv_config s1 (Inst (Arith (asm.Shift sh r1 r2 (Reg r3)))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (asm.Shift sh r1 r2 (Reg r3)))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok two_reg_arith riscv_config implb] in Hok. and_facts Hok.
assert (Hlt : w2n (s1.(regs) r3) < 64).
{ rewrite <- Hasm in Hf. cbn [asmSem.asm inst arith_upd assert set_failed upd_pc set_pc failed read_reg] in Hf.
apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff, N.ltb_lt in Hf. exact Hf. }
destruct sh.
1-3: match goal with |- priced_encoding _ (Inst (Arith (asm.Shift ?sh _ _ _))) _ _ =>
apply priced_alu with [Shift (riscv_shv sh (n2w r1, n2w r2, n2w r3))] end;
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|];
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp;
unfold word_lsl_bv, word_lsr_bv, word_asr_bv; rewrite ?w2n_ext6; fin_regs Hg;
rewrite N.mod_small by exact Hlt; reflexivity.
apply priced_alu with [ArithI (ORI (temp_reg, n2w 0, n2w 64)); ArithR (SUB (temp_reg, temp_reg, n2w r3));
Shift (SLL (temp_reg, n2w r2, temp_reg)); Shift (SRL (n2w r1, n2w r2, n2w r3));
ArithR (OR (n2w r1, n2w r1, temp_reg))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp.
unfold word_lsl_bv, word_lsr_bv, word_asr_bv; rewrite ?w2n_ext6. fin_regs Hg.
apply ror_reg, Hlt.
Qed.

Lemma priced_div s1 s2 ms r1 r2 r3 :
asm_step riscv_config s1 (Inst (Arith (Div r1 r2 r3))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (Div r1 r2 r3))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config] in Hok. and_facts Hok.
assert (Hq : bool_decide (s1.(regs) r3 = n2w 0) = false).
{ rewrite <- Hasm in Hf. cbn [asmSem.asm inst arith_upd assert set_failed upd_pc set_pc failed read_reg] in Hf.
apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff, Bool.negb_true_iff in Hf. exact Hf. }
apply priced_alu with [MulDiv (riscv.DIV (n2w r1, n2w r2, n2w r3))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp. rewrite !(Hg r3) by lia. rewrite Hq.
fin_regs Hg.
Qed.

Lemma priced_longmul s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (LongMul r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (LongMul r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with [MulDiv (MULHU (n2w r1, n2w r3, n2w r4)); MulDiv (MUL (n2w r2, n2w r3, n2w r4))];
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp. fin_regs Hg.
all: first [ rewrite <- mul_long_thm; change (dimword 64) with 18446744073709551616; reflexivity
| unfold word_mul; reflexivity ].
Qed.

Lemma priced_addcarry s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (AddCarry r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (AddCarry r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config two_reg_arith] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with (riscv_ast (Inst (Arith (AddCarry r1 r2 r3 r4))));
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp. fin_regs Hg.
- apply addcarry_flag.
- apply addcarry_sum.
Qed.

Lemma priced_addoverflow s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (AddOverflow r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (AddOverflow r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config two_reg_arith] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with (riscv_ast (Inst (Arith (AddOverflow r1 r2 r3 r4))));
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp. fin_regs Hg.
apply addovf_val.
Qed.

Lemma priced_suboverflow s1 s2 ms r1 r2 r3 r4 :
asm_step riscv_config s1 (Inst (Arith (SubOverflow r1 r2 r3 r4))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Arith (SubOverflow r1 r2 r3 r4))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok arith_ok riscv_config two_reg_arith] in Hok. isa_simp Hok. and_facts Hok. neq_facts.
apply priced_alu with (riscv_ast (Inst (Arith (SubOverflow r1 r2 r3 r4))));
[exact Hs|exact Hr|reflexivity|discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp. fin_regs Hg.
apply subovf_val.
Qed.

Lemma priced_const s1 s2 ms r i :
asm_step riscv_config s1 (Inst (Const r i)) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Const r i)) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok inst_ok] in Hok. apply reg_ok_iff in Hok.
destruct (bool_decide (i = sw2sw (word_extract 11 0 i : word12))) eqn:E1.
{ eassert (Hl : riscv_ast (Inst (Const r i)) = _) by (cbn [riscv_ast]; rewrite E1; reflexivity).
apply priced_alu with (1 := Hs) (2 := Hr) (3 := Hl); [discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
intros r' H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp.
apply bool_decide_spec in E1. rewrite (proj1 (proj2 (proj2 (lemmas.WORD_OR_CLAUSES _)))), <- E1. fin_regs Hg. }
destruct (fcp_index i 31) eqn:E4;
[destruct (bool_decide ((word_extract 63 32 i : word32) = word_2comp (n2w 1))) eqn:Em
|destruct (bool_decide ((word_extract 63 32 i : word32) = n2w 0)) eqn:Ez];
destruct (fcp_index (word_extract 31 0 i : word32) 11) eqn:E3;
try match goal with
| H : bool_decide (_ = word_2comp (n2w 1)) = false |- _ =>
destruct (fcp_index (word_1comp (word_extract 63 32 i : word32)) 11) eqn:E5
| H : bool_decide (_ = n2w 0) = false |- _ =>
destruct (fcp_index (word_extract 63 32 i : word32) 11) eqn:E6
end.
all: eassert (Hl : riscv_ast (Inst (Const r i)) = _)
by (cbn [riscv_ast]; rewrite E1; cbv iota; rewrite E4; rewrite ?Ez, ?Em;
rewrite ?Bool.andb_false_r; cbn [andb orb negb]; cbv iota;
unfold riscv_const32; rewrite ?E3, ?E5, ?E6; cbv iota; cbn [app]; reflexivity).
all: apply priced_alu with (1 := Hs) (2 := Hr) (3 := Hl); [discriminate|reflexivity|rewrite <- Hasm; reflexivity|].
all: intros r' H0 H1 H2 H3 H4 H5; rewrite <- Hasm; asm_unfold; regs_simp; fin_regs Hg.
all: try fcp_to_wb E3; try fcp_to_wb E4; try fcp_to_wb E5; try fcp_to_wb E6.
all: repeat match goal with
| |- context [word_xor (sw2sw (word_concat (word_1comp (word_extract 31 12 ?w)) (n2w 0)))
(sw2sw (word_extract 11 0 ?w))] => rewrite (const32_xori w) by assumption
| |- context [word_add (sw2sw (word_concat (word_extract 31 12 ?w) (n2w 0)))
(sw2sw (word_extract 11 0 ?w))] => rewrite (const32_addi w) by assumption
end.
all: try change (w2n (n2w 32 : word6)) with 32.
all: lazymatch goal with
| |- word_or _ _ = _ => apply combine64_or; assumption
| |- word_xor _ _ = _ => apply combine64_xor; assumption
| |- sw2sw _ = _ => apply (const32_cond i); rewrite <- (wb_fcp i 31) in E4 by reflexivity; rewrite E4;
rewrite ?Ez, ?Em; rewrite ?Bool.andb_false_r; reflexivity
end.
Qed.

Lemma priced_mem s1 s2 ms m r1 r2 w :
asm_step riscv_config s1 (Inst (Mem m r1 (Addr r2 w))) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Inst (Mem m r1 (Addr r2 w))) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _).
cbn [asm_ok inst_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hok Hoff]. and_facts Hok.
assert (Hw : (-2048 <= w2i w <= 2047)%Z).
{ destruct m;
repeat match type of Hoff with context [list.MEM ?x ?l] =>
let v := eval vm_compute in (list.MEM x l) in change (list.MEM x l) with v in Hoff end;
cbv iota in Hoff; isa_simp Hoff;
unfold addr_offset_ok, hw_offset_ok, byte_offset_ok in Hoff; cbn [riscv_config addr_offset hw_offset byte_offset] in Hoff;
rewrite ?Bool.andb_true_iff in Hoff; try (match type of Hoff with _ /\ _ => destruct Hoff as [Hoff _] end); apply offset12, Hoff. }
set (ad := word_add (s1.(regs) r2) w).
assert (Had : word_add (rreg (aregs (A0_of s1 ms)) (n2w r2)) (sw2sw (w2w w : word12)) = ad).
{ cbn [aregs A0_of riscv_targetProof.A0_of]. regs_simp. rewrite Hg by lia. rewrite imm12_id by exact Hw. reflexivity. }
assert (Hpc4 : word_add s1.(pc) (n2w (LENGTH (riscv_enc (Inst (Mem m r1 (Addr r2 w)))))) = word_add s1.(pc) (n2w 4))
by (destruct m; reflexivity).
assert (Hb1 : bytes_in_memory s1.(pc) (riscv_encode (hd (ArithI (ADDI (n2w 0, n2w 0, n2w 0))) (riscv_ast (Inst (Mem m r1 (Addr r2 w))))))
s1.(mem) s1.(mem_domain)).
{ rewrite riscv_enc_flat in Hb. destruct m; cbn [riscv_ast riscv_memop MAP FLAT List.map List.concat hd] in Hb |- *;
rewrite app_nil_r in Hb; exact Hb. }
assert (Hal4 : aligned 2 (word_add s1.(pc) (n2w (4 * 1))) = true) by (apply aligned_add4, Hal).
pose proof Hasm as Hasm'. rewrite Hpc4 in Hasm'.
destruct m; cbn [riscv_ast riscv_memop hd] in Hb1;
first [ rewrite asm_Load in Hasm' | rewrite asm_Load8 in Hasm' | rewrite asm_Load16 in Hasm'
| rewrite asm_Load32 in Hasm' | rewrite asm_Store in Hasm' | rewrite asm_Store8 in Hasm'
| rewrite asm_Store16 in Hasm' | rewrite asm_Store32 in Hasm' ];
first [ destruct (load_facts _ _ _ _ _ _ _ Hbe Hasm' Hf) as (F1 & F2 & F3 & F4 & F5)
| destruct (store_facts _ _ _ _ _ _ _ Hbe Hasm' Hf) as (F1 & F2 & F3 & F4 & F5) ];
fold ad in F2, F3, F4, F5;
change (LOG2 8) with 3 in F4; change (LOG2 4) with 2 in F4; change (LOG2 2) with 1 in F4;
change (LOG2 1) with 0 in F4.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (Inst (Mem ?mm _ _)) _ _ =>
eapply (priced_sim s1 _ _ ms (riscv_ast (Inst (Mem mm r1 (Addr r2 w)))) Hs Hr (N.le_refl _)); [discriminate| |] end.
all: assert (Had' : word_add (rreg (riscv_targetProof.gregs (embedriscv_state ms)) (n2w r2)) (sw2sw (w2w w : word12)) = ad) by exact Had.
all: assert (Had'' : word_add (riscv_targetProof.gregs (embedriscv_state ms) (n2w r2)) (sw2sw (w2w w : word12)) = ad)
by (rewrite Hg by lia; rewrite imm12_id by exact Hw; reflexivity).
all: cbn [riscv_ast riscv_memop run_ok arun].
all: try (split; [reflexivity|split; [exact Hb1|split; [cbn [mem_ok aregs A0_of riscv_targetProof.A0_of]; rewrite ?Had'; first [exact F4|exact Logic.I]
|split; [cbn [acc_ok aregs A0_of riscv_targetProof.A0_of]; rewrite ?Had'; exact F5|cbn [aexec apc A0_of riscv_targetProof.A0_of]; exact Hal4]]]]).
all: unfold QA_of; cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of]; rewrite ?Had'.
all: split; [rewrite F1; reflexivity|split].
all: try (intros a Ha; rewrite F2; regs_simp; rewrite ?Had', ?Had'', ?(Hg r1) by lia;
lazymatch goal with |- ?x = ?x => reflexivity end).
all: intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5); rewrite F3; regs_simp; rewrite ?Had', ?Had''; fin_regs Hg.
Qed.

Lemma priced_alu_gen s1 i s2 ms l :
asm_step riscv_config s1 i s2 -> target_state_rel riscv_target s1 ms ->
riscv_ast i = l -> l <> [] -> forallb is_alu l = true ->
s2.(pc) = word_add s1.(pc) (n2w (LENGTH (riscv_enc i))) -> s2.(mem) = s1.(mem) ->
(forall r, r < 32 -> r <> 0 -> r <> 2 -> r <> 3 -> r <> 4 -> r <> 31 ->
aregs (arun (A0_of s1 ms) l) (n2w r) = s2.(regs) r) ->
priced_encoding s1 i s2 ms.
Proof.
intros Hs Hr Hl Hne Hall Hpc2 Hm Hregs.
destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & _ & Hasm & _).
pose proof Hs as (Hb & _).
destruct (alu_run s1 i s1.(mem_domain) l (A0_of s1 ms) Hal Hl Hne Hall Hb eq_refl eq_refl)
as (Hrun & Hpc & Hmem).
unfold A0_of in *.
apply (priced_sim s1 i s2 ms l Hs Hr ltac:(rewrite Hl; reflexivity) Hne Hrun).
split; [|split].
- rewrite Hpc, Hpc2. reflexivity.
- intros a Ha. rewrite Hmem, Hm. reflexivity.
- intros r Hr0 Hav. apply avoid_iff in Hav as (H0 & H2 & H3 & H4 & H31). apply Hregs; assumption.
Qed.

Lemma priced_loc s1 s2 ms r w :
asm_step riscv_config s1 (Loc r w) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Loc r w) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hok Hw]. apply reg_ok_iff in Hok.
apply loc_ok_range in Hw as [Hw _].
apply priced_alu_gen with (riscv_ast (Loc r w)); [exact Hs|exact Hr|reflexivity|discriminate|reflexivity
|rewrite <- Hasm; reflexivity|rewrite <- Hasm; reflexivity|].
intros r' H0 H1 H2 H3 H4 H5; rewrite <- Hasm; cbn [riscv_ast]; asm_unfold; regs_simp; fin_regs Hg.
rewrite <- lemmas.WORD_ADD_ASSOC. rewrite hi_lo by exact Hw. reflexivity.
Qed.

Lemma priced_jump s1 s2 ms a :
asm_step riscv_config s1 (Jump a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Jump a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _). cbn [asm_ok] in Hok. apply jump_off_ok in Hok as [Hw Ha].
rewrite riscv_enc_flat in Hb.
destruct (word_le min21 a && word_le a max21)%bool eqn:Er.
- assert (Hl : riscv_ast (Jump a) = [Branch (JAL (n2w 0, w2w (word_lsr a 1)))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 _].
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms [Branch (JAL (n2w 0, w2w (word_lsr a 1)))] Hs Hr ltac:(rewrite Hl; reflexivity)); [discriminate| |].
+ cbn [run_ok]. split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption.
rewrite <- Hasm. cbn [asmSem.asm jump_to_offset upd_pc set_pc pc mem regs]. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. apply Hg; lia.
- assert (Hl : riscv_ast (Jump a) = [ArithI (AUIPC (temp_reg, word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20));
Branch (JALR (n2w 0, temp_reg, word_extract 11 0 a : word12))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 Hb]. apply bytes1 in Hb as [Hb1 _].
assert (Hlen : LENGTH (riscv_enc (Jump a)) = 8) by (rewrite riscv_enc_flat, Hl; reflexivity).
assert (Ht : word_and (word_add (word_add s1.(pc) (sw2sw (word_concat (word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20) (n2w 0 : word12) : word32)))
(sw2sw (word_extract 11 0 a : word12))) (sw2sw (n2w 2 : word2)) = word_add s1.(pc) a).
{ rewrite <- lemmas.WORD_ADD_ASSOC, hi_lo by exact Hw. apply and_m2.
apply (word_bit0_aligned _ 2); [apply aligned_add; assumption|lia]. }
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms (riscv_ast (Jump a)) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |].
+ cbn [run_ok]. split; [split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]]|split].
* cbn [aexec apc A0_of riscv_targetProof.A0_of]. apply (aligned_add4 _ 1), Hal.
* split; [reflexivity|]. cbn [aexec apc A0_of riscv_targetProof.A0_of]. exact (pcs_in (Jump a) _ 1 ltac:(rewrite Hlen; lia)).
* split; [reflexivity|split; [exact Hb1|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc aregs A0_of riscv_targetProof.A0_of]. unfold temp_reg. regs_simp. rewrite Ht. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. unfold temp_reg. regs_simp. rewrite Ht.
rewrite <- Hasm. cbn [asmSem.asm jump_to_offset upd_pc set_pc pc mem regs]. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. apply Hg; lia.
Qed.

Lemma priced_call s1 s2 ms a :
asm_step riscv_config s1 (Call a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (Call a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & Hlr & _). cbn [link_reg riscv_config] in Hlr.
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [_ Hok]. apply jump_off_ok in Hok as [Hw Ha].
rewrite riscv_enc_flat in Hb.
destruct (word_le min21 a && word_le a max21)%bool eqn:Er.
- assert (Hl : riscv_ast (Call a) = [Branch (JAL (n2w 1, w2w (word_lsr a 1)))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
assert (Hlen : LENGTH (riscv_enc (Call a)) = 4) by (rewrite riscv_enc_flat, Hl; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 _].
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms [Branch (JAL (n2w 1, w2w (word_lsr a 1)))] Hs Hr ltac:(rewrite Hl; reflexivity)); [discriminate| |].
+ cbn [run_ok]. split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. rewrite near21 by assumption.
rewrite <- Hasm, Hlen. cbn [asmSem.asm jump_to_offset upd_pc upd_reg set_regs set_pc pc mem regs lr].
rewrite Hlr. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. fin_regs Hg.
- assert (Hl : riscv_ast (Call a) = [ArithI (AUIPC (n2w 1, word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20));
Branch (JALR (n2w 1, n2w 1, word_extract 11 0 a : word12))]) by (cbn [riscv_ast]; rewrite Er; reflexivity).
rewrite Hl in Hb. apply bytes1 in Hb as [Hb0 Hb]. apply bytes1 in Hb as [Hb1 _].
assert (Hlen : LENGTH (riscv_enc (Call a)) = 8) by (rewrite riscv_enc_flat, Hl; reflexivity).
assert (Ht : word_and (word_add (word_add s1.(pc) (sw2sw (word_concat (word_extract 31 12 (word_sub a (sw2sw (word_extract 11 0 a : word12))) : word20) (n2w 0 : word12) : word32)))
(sw2sw (word_extract 11 0 a : word12))) (sw2sw (n2w 2 : word2)) = word_add s1.(pc) a).
{ rewrite <- lemmas.WORD_ADD_ASSOC, hi_lo by exact Hw. apply and_m2.
apply (word_bit0_aligned _ 2); [apply aligned_add; assumption|lia]. }
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms (riscv_ast (Call a)) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |].
+ cbn [run_ok]. split; [split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]]|split].
* cbn [aexec apc A0_of riscv_targetProof.A0_of]. apply (aligned_add4 _ 1), Hal.
* split; [reflexivity|]. cbn [aexec apc A0_of riscv_targetProof.A0_of]. exact (pcs_in (Call a) _ 1 ltac:(rewrite Hlen; lia)).
* split; [reflexivity|split; [exact Hb1|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc aregs A0_of riscv_targetProof.A0_of]. regs_simp. rewrite Ht. apply aligned_add; assumption.
+ unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. regs_simp. rewrite Ht.
rewrite <- Hasm, Hlen. cbn [asmSem.asm jump_to_offset upd_pc upd_reg set_regs set_pc pc mem regs lr].
rewrite Hlr. split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. fin_regs Hg.
rewrite add_n2w_add. reflexivity.
Qed.

Lemma priced_jumpreg s1 s2 ms r :
asm_step riscv_config s1 (JumpReg r) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (JumpReg r) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _ & _ & Halign & _). cbn [code_alignment riscv_config] in Halign.
cbn [asm_ok] in Hok. apply reg_ok_iff in Hok.
assert (Har : aligned 2 (s1.(regs) r) = true).
{ rewrite <- Hasm in Hf. cbn [asmSem.asm upd_pc set_pc assert set_failed failed read_reg] in Hf.
rewrite Halign in Hf. apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff in Hf. exact Hf. }
rewrite riscv_enc_flat in Hb. cbn [riscv_ast] in Hb. apply bytes1 in Hb as [Hb0 _].
assert (Ht : word_and (word_add (rreg (riscv_targetProof.gregs (embedriscv_state ms)) (n2w r)) (sw2sw (n2w 0 : word12))) (sw2sw (n2w 2 : word2)) = s1.(regs) r).
{ regs_simp. rewrite Hg by lia. change (sw2sw (n2w 0 : word12) : word64) with (n2w 0 : word64).
rewrite add_n2w_0. apply and_m2. apply (word_bit0_aligned _ 2); [exact Har|lia]. }
unfold A0_of in *.
apply (priced_sim s1 _ s2 ms (riscv_ast (JumpReg r)) Hs Hr (N.le_refl _)); cbn [riscv_ast]; [discriminate| |].
- cbn [run_ok]. split; [reflexivity|split; [exact Hb0|split; [exact Logic.I|split; [exact Logic.I|]]]].
cbn [aexec apc aregs A0_of riscv_targetProof.A0_of]. rewrite Ht. exact Har.
- unfold QA_of; cbn [arun aexec aregs apc amem A0_of riscv_targetProof.A0_of]. rewrite Ht.
rewrite <- Hasm. cbn [asmSem.asm upd_pc set_pc assert set_failed pc mem regs read_reg].
split; [reflexivity|split; [reflexivity|]].
intros r' H0 Hav; apply avoid_iff in Hav as (H1 & H2 & H3 & H4 & H5). regs_simp. apply Hg; lia.
Qed.

Lemma priced_jc_reg s1 s2 ms c r1 r2 a :
asm_step riscv_config s1 (JumpCmp c r1 (Reg r2) a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (JumpCmp c r1 (Reg r2) a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _).
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hoff Hok].
unfold cmp_ok, reg_imm_ok in Hok.
apply cjump_ok in Hoff as [Hw Ha]. and_facts Hok.
rewrite riscv_enc_flat in Hb.
destruct (word_le (word_2comp (n2w 4092)) a && word_le a (n2w 4095))%bool eqn:Er.
- pose proof (near_range a Er) as Hn.
destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); rewrite ?add_n2w_44 in *.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) (s1.(regs) r2)) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ => unfold A0_of in *; apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |] end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia.
all: rewrite ?ge_lt, ?hs_lo; cbn [word_cmp] in Ec; rewrite ?Ec; cbv iota.
all: rewrite ?off12_0, ?off12_2 by assumption; rewrite ?add_sub_k, ?add_n2w_44.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite Ec;
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
- destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); addr_norm.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) (s1.(regs) r2)) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
lazymatch goal with
| |- context [JumpCmp NotEqual _ _ _] => idtac
| |- context [JumpCmp NotLess _ _ _] => idtac
| |- context [JumpCmp NotLower _ _ _] => idtac
| |- context [JumpCmp NotTest _ _ _] => idtac
| _ => idtac end;
lazymatch type of Ec with
| _ = true => apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |]
| _ = false => apply (priced_sim s1 _ s2 ms (removelast (riscv_ast ii)) Hs Hr ltac:(rewrite Hl; vm_compute; congruence)); rewrite Hl; cbn [removelast]; [discriminate| |]
end end.
all: cbn [word_cmp] in Ec;
try lazymatch type of Ec with
| negb _ = true => apply Bool.negb_true_iff in Ec
| negb _ = false => apply Bool.negb_false_iff in Ec end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia.
all: rewrite ?ge_lt, ?hs_lo; rewrite ?Ec; cbn [negb]; cbv iota.
all: sub_norm; rewrite ?(off20 a 2), ?(off20 a 4) by (first [assumption|lia]); sub_norm.
all: try change (word_lsl (sw2sw (n2w 4 : word12) : word64) 1) with (n2w 8 : word64).
all: rewrite ?add_sub_k; addr_norm; rewrite ?add_sub_k.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite ?Ec; cbn [negb];
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
Qed.

Lemma priced_jc_imm s1 s2 ms c r1 i a :
asm_step riscv_config s1 (JumpCmp c r1 (Imm i) a) s2 -> target_state_rel riscv_target s1 ms ->
priced_encoding s1 (JumpCmp c r1 (Imm i) a) s2 ms.
Proof.
intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (Hal & Hbe & Hasm & Hf & Hok & Hg).
pose proof Hs as (Hb & _).
cbn [asm_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hoff Hok].
unfold cmp_ok, reg_imm_ok in Hok.
apply cjump_ok in Hoff as [Hw Ha]. apply Bool.andb_true_iff in Hok as [Hok Hi].
apply imm_cmp_ok in Hi. apply reg_ok_iff in Hok.
rewrite riscv_enc_flat in Hb.
destruct (word_le (word_2comp (n2w 4092)) a && word_le a (n2w 4095))%bool eqn:Er.
- pose proof (near_range a Er) as Hn.
destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); rewrite ?add_n2w_44 in *.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) i) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ => unfold A0_of in *; apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |] end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia;
rewrite ?imm12_id by exact Hi; rewrite ?(proj1 (proj2 (proj2 (lemmas.WORD_OR_CLAUSES _)))).
all: rewrite ?ge_lt, ?hs_lo; cbn [word_cmp] in Ec; rewrite ?Ec; cbv iota.
all: rewrite ?off12_0, ?off12_2 by assumption; rewrite ?add_sub_k, ?add_n2w_44.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite Ec;
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
- destruct c.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
eassert (Hl : riscv_ast ii = _) by (cbn [riscv_ast]; rewrite Er; reflexivity);
assert (Hlen : LENGTH (riscv_enc ii) = 4 * LENGTH (riscv_ast ii))
by (rewrite riscv_enc_flat; apply LENGTH_FLAT_encode) end.
all: rewrite Hl in Hb, Hlen; cbn [LENGTH] in Hlen; repeat (apply bytes1 in Hb as [? Hb]); addr_norm.
all: cbn [N.succ N.mul] in Hlen.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ (JumpCmp ?cc _ _ _) _ _ =>
destruct (word_cmp cc (s1.(regs) r1) i) eqn:Ec end.
all: unfold A0_of in *.
all: match goal with |- priced_encoding _ ?ii _ _ =>
lazymatch goal with
| |- context [JumpCmp NotEqual _ _ _] => idtac
| |- context [JumpCmp NotLess _ _ _] => idtac
| |- context [JumpCmp NotLower _ _ _] => idtac
| |- context [JumpCmp NotTest _ _ _] => idtac
| _ => idtac end;
lazymatch type of Ec with
| _ = true => apply (priced_sim s1 _ s2 ms (riscv_ast ii) Hs Hr (N.le_refl _)); rewrite Hl; [discriminate| |]
| _ = false => apply (priced_sim s1 _ s2 ms (removelast (riscv_ast ii)) Hs Hr ltac:(rewrite Hl; vm_compute; congruence)); rewrite Hl; cbn [removelast]; [discriminate| |]
end end.
all: cbn [word_cmp] in Ec;
try lazymatch type of Ec with
| negb _ = true => apply Bool.negb_true_iff in Ec
| negb _ = false => apply Bool.negb_false_iff in Ec end.
all: cbn [run_ok arun]; unfold step_pre, QA_of, PA_of;
cbn [aexec aregs apc amem A0_of riscv_targetProof.A0_of mem_ok acc_ok supported]; unfold temp_reg; regs_simp; rewrite ?Hg by lia;
rewrite ?imm12_id by exact Hi; rewrite ?(proj1 (proj2 (proj2 (lemmas.WORD_OR_CLAUSES _)))).
all: rewrite ?ge_lt, ?hs_lo; rewrite ?Ec; cbn [negb]; cbv iota.
all: sub_norm; rewrite ?(off20 a 2), ?(off20 a 4) by (first [assumption|lia]); sub_norm.
all: try change (word_lsl (sw2sw (n2w 4 : word12) : word64) 1) with (n2w 8 : word64).
all: rewrite ?add_sub_k; addr_norm; rewrite ?add_sub_k.
all: solve_sp.
all: try (rewrite <- Hasm; unfold asmSem.asm, reg_imm, read_reg; cbn [word_cmp]; rewrite ?Ec; cbn [negb];
cbn [jump_to_offset upd_pc set_pc pc mem regs]).
all: solve_sp.
all: jc_qa Hlen Hg.
Qed.

Lemma priced_all s1 i s2 ms :
asm_step riscv_config s1 i s2 -> target_state_rel riscv_target s1 ms -> priced_encoding s1 i s2 ms.
Proof.
intros Hs Hr.
destruct i as [ii| a | c r ri a | a | r | r a].
- destruct ii as [| r w | ar | m r [r2 w] | f].
+ apply priced_skip; assumption.
+ apply priced_const; assumption.
+ destruct ar as [b r1 r2 [r3|w]|sh r1 r2 [r3|w]|r1 r2 r3|r1 r2 r3 r4|r1 r2 r3 r4 r5|r1 r2 r3 r4|r1 r2 r3 r4|r1 r2 r3 r4].
* apply priced_binop_reg; assumption.
* apply priced_binop_imm; assumption.
* apply priced_shift_reg; assumption.
* apply priced_shift_imm; assumption.
* apply priced_div; assumption.
* apply priced_longmul; assumption.
* exfalso. destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & Hok & _).
cbn [asm_ok inst_ok arith_ok] in Hok. isa_simp Hok. discriminate Hok.
* apply priced_addcarry; assumption.
* apply priced_addoverflow; assumption.
* apply priced_suboverflow; assumption.
+ apply priced_mem; assumption.
+ exfalso. destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & Hok & _).
cbn [asm_ok inst_ok] in Hok. destruct f; cbn [fp_ok] in Hok; unfold fp_reg_ok in Hok;
cbn [fp_reg_count riscv_config] in Hok; rewrite ?ltb0, ?Bool.andb_false_r in Hok; discriminate Hok.
- apply priced_jump; assumption.
- destruct ri; [apply priced_jc_reg|apply priced_jc_imm]; assumption.
- apply priced_call; assumption.
- apply priced_jumpreg; assumption.
- apply priced_loc; assumption.
Qed.
End Qzeb.

Module Qzec.
Import Base.
Import arithmetic.
Import words alignment byte.

Import list.
Import list_to_set.
Import rich_list.
Import option pair.
Import pred_set.
Import alist.
Import relation.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm asmSem asmProps.

Import targetSem.

Import targetProps.

Import SubmissionModel.
Import Configuration TargetProperties.
Import Submission BootstrapComposition BootstrapEvaluator BootstrapSteps.
Import Qzea Qzeb.
Open Scope N_scope.


(** A costed evaluator edge retains both evaluator equations used by
    lab_to_target, even when the interference sequence is shifted. *)
Theorem encoded_evaluator_step {F} (c : machine_config 64 ReducedTypes.riscv_state RiscVProjection)
(s1 : asm_state 64) ms1 (io : ffi_state F) i :
target c = riscvTarget ->
encoder_correct c.(target) /\
prog_addresses c = mem_domain s1 /\
ffi_entry_pcs_disjoint c s1 (LENGTH (encode (config c.(target)) i)) /\
interference_ok c.(next_interfer) (proj c.(target) s1.(mem_domain)) /\
asm_step (config c.(target)) s1 i
(asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) /\
target_state_rel c.(target) s1 ms1 ->
let s2 := asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1 in
exists l ms2, l <= LENGTH (riscv_target.riscv_ast i) /\ forall k,
evaluate c io (k+l) ms1 = evaluate (shift_interfer l c) io k ms2 /\
find_next_interference c io (k+l) ms1 = find_next_interference (shift_interfer l c) io k ms2 /\
target_state_rel c.(target) s2 ms2 /\ l <> 0.
Proof.
intros Et [[Hok _] [Hdm [Hdis [Hint [Hstep Hrel]]]]] s2.
assert (priced : priced_encoding s1 i s2 ms1).
{ unfold s2; rewrite Et. apply Qzeb.priced_all; rewrite Et in Hstep,Hrel; assumption. }
destruct priced as [n [bound Hn]]. cbv zeta in Hn. rewrite <- Et in Hn.
pose proof Hstep as (Hb & _ & _ & _ & _ & _ & Hasm_ok).
assert (Hne : encode (config c.(target)) i <> []).
{ apply enc_ok_not_empty. split; [exact (proj1 Hok)|exact Hasm_ok]. }
assert (Hlen : 0 < LENGTH (encode (config c.(target)) i)).
{ destruct (encode (config c.(target)) i); [contradiction|cbn [LENGTH]; lia]. }
destruct Hrel as (Rok & Rpc & Rmem & Rregs & Rfp).
destruct (evaluate_EQ_evaluate_lemma n ms1 c s1.(mem_domain) i s1.(pc) s2 io) as [ms2 H].
{ split; [|split; [exact Rok|split; [exact Hdm|split; [exact Hint|split; [|split; [|split; [|split]]]]]]].
- rewrite Rpc, Hdm. split.
+ pose proof (bytes_in_memory_in_domain _ _ _ _ 0 (conj Hb Hlen)) as Hd.
rewrite (proj1 lemmas.WORD_ADD_0) in Hd. exact Hd.
+ intros Hm. unfold ffi_entry_pcs_disjoint in Hdis. rewrite DISJOINT_ALT in Hdis.
apply (Hdis _ Hm). exists 0. rewrite (proj1 lemmas.WORD_ADD_0). split; [reflexivity|exact Hlen].
- intros s ms (H1 & _). exact H1.
- intros m1 m2 E. destruct (proj2 Hok m1 m2 s1 E) as (_ & E1 & E2 & E3).
split; [exact E1|split; [exact E2|exact E3]].
- intros env Henv.
destruct (Hn (fun k => env (n - k))) as [Ha _].
{ intros j ms. apply Henv. }
revert Ha. apply asserts_WEAKEN. intros j Hj. split; [|intros P; exact P].
apply functional_extensionality; intros x. cbn beta. f_equal. lia.
- destruct (Hn c.(next_interfer)) as [_ Ha2]; [exact Hint|].
exact Ha2.
- exists 0. rewrite N.mul_0_l, (proj1 lemmas.WORD_ADD_0). split; [exact Rpc|split; [exact Hlen|]].
apply (bytes_in_memory_DIFF _ c.(prog_addresses) (set c.(ffi_entry_pcs))).
split; [reflexivity|split; [|exact Hdis]].
apply (bytes_in_memory_change_mem _ _ s1.(mem)). split; [rewrite Hdm; exact Hb|].
intros m Hm. symmetry. apply Rmem.
exact (bytes_in_memory_in_domain _ _ _ _ m (conj Hb Hm)). }

exists (n+1),ms2. split; [exact bound|]. intros k.
destruct (H k) as [E [E' R]]. split; [exact E|]. split; [exact E'|]. split; [exact R|lia].
Qed.
(** Preserve the encoder's dynamic instruction count through the evaluator
    bridge. An untaken long branch can use fewer instructions than its image. *)
Theorem priced_evaluator {F} (io : ffi_state F) s1 ms1 (i : asm.asm 64) :
let c := machineConfig baselineSubmission in
let s2 := after s1 i in
prog_addresses c = mem_domain s1 ->
ffi_entry_pcs_disjoint c s1 (LENGTH (riscv_target.riscv_enc i)) ->
asm_step riscv_target.riscv_config s1 i s2 ->
target_state_rel riscvTarget s1 ms1 ->
exists cost ms2, cost <= LENGTH (riscv_target.riscv_ast i) /\
ClockShift c io cost ms1 ms2 /\ target_state_rel riscvTarget s2 ms2.
Proof.
intros c s2 Hdm Hdis Hstep Hrel.
destruct (encoded_evaluator_step c s1 ms1 io i eq_refl) as [n [ms2 [bound E]]].
{ split; [exact ReducedEncoderCases.reduced_riscv_encoder_correct|].
split; [exact Hdm|]. split; [exact Hdis|].
split; [apply identity_interference_ok|auto]. }
exists n,ms2. split; [exact bound|]. split.
- intros k. rewrite (proj1 (E k)),identity_interference_shift by reflexivity. reflexivity.
- exact (proj1 (proj2 (proj2 (E 0)))).
Qed.
End Qzec.

Module Qzed.
Import Base.
Import arithmetic.
Import words alignment byte.

Import list.
Import list_to_set.
Import rich_list.
Import option pair.
Import pred_set.
Import alist.
Import relation.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm asmSem asmProps.

Import targetSem.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic.

Import ReducedTypes Configuration.
Import Qzec.
Open Scope N_scope.
Section Padding.
Context {Ffi : Type}.
Theorem priced_padding : forall n (s1 : asm_state 64) (ms1 : riscv_state) (c : machine_config 64 riscv_state RiscVProjection)
(io : ffi_state Ffi),
target c = riscvTarget ->
encoder_correct c.(target) /\
c.(prog_addresses) = s1.(asmSem.mem_domain) /\
ffi_entry_pcs_disjoint c s1
(n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip))) /\
interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
bytes_in_memory s1.(asmSem.pc)
(FLAT (REPLICATE n (encode (asmProps.config c.(target)) (Inst asm.Skip)))) s1.(asmSem.mem)
s1.(asmSem.mem_domain) /\
(match asm.link_reg (asmProps.config c.(target)) with NONE => True | SOME r => s1.(asmSem.lr) = r end) /\
(s1.(asmSem.be) = big_endian (asmProps.config c.(target))) /\
s1.(asmSem.align) = code_alignment (asmProps.config c.(target)) /\ ~ s1.(asmSem.failed) /\
target_state_rel c.(target) s1 ms1 ->
exists l ms2, l <= n /\ forall k,
targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
find_next_interference c io (k + l) ms1 =
find_next_interference (shift_interfer l c) io k ms2 /\
target_state_rel c.(target)
(asmSem.upd_pc
(s1.(asmSem.pc) +
n2w (n * LENGTH (encode (asmProps.config c.(target)) (Inst asm.Skip)))) s1)
ms2.
Proof.
induction n as [|n IH] using N.peano_ind;
intros s1 ms1 c io Et (Henc & Hdom & Hdis & Hint & Hb & Hlr & Hbe & Hal & Hf & Hrel).
- exists 0%N, ms1. split; [lia|]. intros k. rewrite shift_interfer_0, N.add_0_r. unfold I.
split; [reflexivity|split; [reflexivity|]].
rewrite N.mul_0_l, (proj1 WORD_ADD_0), upd_pc_with_pc. exact Hrel.
- set (cfg := asmProps.config c.(target)) in *.
set (sk := encode cfg (Inst asm.Skip)) in *.
rewrite (proj2 (REPLICATE_thm n sk)) in Hb. cbn [FLAT concat] in Hb.
apply bytes_in_memory_APPEND in Hb as [Hb1 Hb2].
destruct (encoded_evaluator_step c s1 ms1 io (Inst asm.Skip) Et) as (l & ms2 & Bound & Hl).
{ split; [exact Henc|split; [exact Hdom|split; [|split; [exact Hint|split; [|exact Hrel]]]]].
- apply (ffi_entry_pcs_disjoint_LENGTH_shorter c s1 (SUC n * LENGTH sk)).
split; [exact Hdis|]. fold cfg sk. lia.
- unfold asm_step. fold cfg sk. split; [exact Hb1|]. split; [exact Hlr|].
split; [exact Hbe|]. split; [exact Hal|]. split; [reflexivity|].
split; [exact Hf|]. apply asm_Skip_ok. }
fold cfg sk in Hl.
destruct (IH (asmSem.upd_pc (s1.(asmSem.pc) + n2w (LENGTH sk)) s1) ms2
(shift_interfer l c) io Et) as (l' & ms2' & Bound' & Hl').
{ rewrite shift_interfer_target. fold cfg sk.
split; [exact Henc|]. split; [exact Hdom|].
split.
{ unfold ffi_entry_pcs_disjoint in *. rewrite DISJOINT_ALT in *.
intros x Hx (a0 & -> & Ha). apply (Hdis _ Hx).
exists (LENGTH sk + a0)%N. cbn [asmSem.upd_pc asmSem.set_pc asmSem.pc].
split; [|lia]. rewrite <- WORD_ADD_ASSOC, word_add_n2w. reflexivity. }
split; [intros i ms; apply Hint|].
split; [exact Hb2|]. split; [exact Hlr|]. split; [exact Hbe|].
split; [exact Hal|]. split; [exact Hf|].
destruct (Hl 0%N) as (_ & _ & H & _). exact H. }
exists (l' + l)%N, ms2'. split; [change (l <= 1) in Bound; lia|]. intros k.
destruct (Hl (k + l')%N) as (E1 & E2 & _ & _).
destruct (Hl' k) as (E1' & E2' & E3').
rewrite shift_interfer_target in E3'. fold cfg sk in E3'.
rewrite shift_interfer_intro in E1', E2'.
rewrite N.add_assoc, E1, E2, E1', E2'. split; [reflexivity|split; [reflexivity|]].
revert E3'. unfold asmSem.upd_pc, asmSem.set_pc; cbn [asmSem.pc asmSem.regs asmSem.fp_regs
asmSem.mem asmSem.mem_domain asmSem.lr asmSem.align asmSem.be asmSem.failed].
match goal with |- target_state_rel _ ?x _ -> target_state_rel _ ?y _ =>
replace y with x; [exact (fun H => H)|] end.
f_equal. word_arith.
Qed.

Theorem priced_padded_instruction : forall (c : machine_config 64 riscv_state RiscVProjection) (s1 : asm_state 64) ms1
(io : ffi_state Ffi) i s2 bytes,
target c = riscvTarget ->
encoder_correct c.(target) /\
c.(prog_addresses) = s1.(asmSem.mem_domain) /\
ffi_entry_pcs_disjoint c s1 (LENGTH bytes) /\
interference_ok c.(next_interfer) (proj c.(target) s1.(asmSem.mem_domain)) /\
bytes_in_memory s1.(asmSem.pc) bytes s2.(asmSem.mem) s1.(asmSem.mem_domain) /\
asm_step_nop bytes (asmProps.config c.(target)) s1 i s2 /\
s2 = asm i (s1.(asmSem.pc) + n2w (LENGTH bytes))%w s1 /\
target_state_rel c.(target) s1 ms1 /\
(forall x, i <> asm.Call x) ->
exists l ms2, 4*l <= LENGTH bytes /\ forall k,
targetSem.evaluate c io (k + l) ms1 = targetSem.evaluate (shift_interfer l c) io k ms2 /\
find_next_interference c io (k + l) ms1 =
find_next_interference (shift_interfer l c) io k ms2 /\
target_state_rel c.(target) s2 ms2 /\ l <> 0%N.
Proof.
intros c s1 ms1 io i s2 bytes Et (Henc & Hdom & Hdis & Hint & Hb2 & Hnop & Hs2 & Hrel & Hcall).
destruct Hnop as (Hb & Hen & Hlr & Hbe & Hal & _ & Hf & Hok).
subst s2.
set (cfg := asmProps.config c.(target)) in *.
apply enc_with_nop_thm in Hen as [n Hbytes].
set (ei := encode cfg i) in *. set (sk := encode cfg (Inst asm.Skip)) in *.
rewrite Hbytes in Hb. apply bytes_in_memory_APPEND in Hb as [Hb1 _].
destruct (encoded_evaluator_step c s1 ms1 io i Et) as (l & ms2 & Bound & Hl).
{ split; [exact Henc|]. split; [exact Hdom|]. split.
{ apply (ffi_entry_pcs_disjoint_LENGTH_shorter c s1 (LENGTH bytes)).
split; [exact Hdis|]. rewrite Hbytes, LENGTH_app. fold cfg ei. lia. }
split; [exact Hint|]. split; [|exact Hrel].
unfold asm_step. fold cfg ei. split; [exact Hb1|]. split; [exact Hlr|].
split; [exact Hbe|]. split; [exact Hal|]. split; [reflexivity|].
split; [|exact Hok].
rewrite (asm_failed_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH bytes))%w). exact Hf. }
assert (Elen : LENGTH ei = 4*LENGTH (riscv_target.riscv_ast i)).
{ unfold ei,cfg. rewrite Et. apply riscv_targetProof.len_enc_ast. }
assert (Slen : LENGTH sk = 4) by (unfold sk,cfg; rewrite Et; reflexivity).
assert (total : LENGTH bytes = LENGTH ei + n*LENGTH sk).
{ rewrite Hbytes,LENGTH_app,LENGTH_FLAT_REPLICATE. reflexivity. }
fold cfg ei in Hl.
destruct (asm_pc_cases i s1 Hcall) as [Hind|Hupd].
- exists l, ms2. split; [lia|]. intros k. destruct (Hl k) as (E1 & E2 & E3 & E4).
split; [exact E1|]. split; [exact E2|]. split; [|exact E4].
rewrite (Hind _ (s1.(asmSem.pc) + n2w (LENGTH ei))%w). exact E3.
- set (smid := asm i (s1.(asmSem.pc) + n2w (LENGTH ei))%w s1) in *.
destruct (asm_consts i (s1.(asmSem.pc) + n2w (LENGTH ei))%w s1) as (Cbe & Clr & Cal & Cdom).
fold smid in Cbe, Clr, Cal, Cdom.
assert (Hpc : smid.(asmSem.pc) = (s1.(asmSem.pc) + n2w (LENGTH ei))%w).
{ unfold smid. rewrite (Hupd (s1.(asmSem.pc) + n2w (LENGTH ei))%w). reflexivity. }
destruct (priced_padding n smid ms2 (shift_interfer l c) io Et) as (l' & ms2' & Bound' & Hl').
{ rewrite shift_interfer_target. fold cfg sk.
split; [exact Henc|]. split; [rewrite Cdom; exact Hdom|].
split.
{ unfold ffi_entry_pcs_disjoint in *. rewrite DISJOINT_ALT in *.
intros x Hx (a0 & -> & Ha). apply (Hdis _ Hx).
exists (LENGTH ei + a0)%N. rewrite Hpc.
split; [rewrite <- WORD_ADD_ASSOC, word_add_n2w; reflexivity|].
rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. fold ei sk. lia. }
split; [rewrite Cdom; intros j ms; apply Hint|].
split.
{ rewrite Hbytes in Hb2. apply bytes_in_memory_APPEND in Hb2 as [_ Hb2].
rewrite Hpc, Cdom. fold ei sk in Hb2.
rewrite (asm_mem_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH ei))%w) in Hb2.
exact Hb2. }
split; [rewrite Clr; exact Hlr|]. split; [rewrite Cbe; exact Hbe|].
split; [rewrite Cal; exact Hal|].
split; [unfold smid; rewrite (asm_failed_ignore_new_pc i (s1.(asmSem.pc) + n2w (LENGTH bytes))%w); exact Hf|].
destruct (Hl 0%N) as (_ & _ & H & _). exact H. }
exists (l' + l)%N, ms2'. split; [lia|]. intros k.
destruct (Hl (k + l')%N) as (E1 & E2 & _ & E4).
destruct (Hl' k) as (E1' & E2' & E3').
rewrite shift_interfer_target in E3'. fold cfg sk in E3'.
rewrite shift_interfer_intro in E1', E2'.
rewrite N.add_assoc, E1, E2, E1', E2'. split; [reflexivity|split; [reflexivity|]].
split; [|lia].
revert E3'. rewrite Hpc. unfold smid.
rewrite (Hupd (s1.(asmSem.pc) + n2w (LENGTH ei))%w), (Hupd (s1.(asmSem.pc) + n2w (LENGTH bytes))%w).
unfold asmSem.upd_pc, asmSem.set_pc; cbn [asmSem.pc asmSem.regs asmSem.fp_regs
asmSem.mem asmSem.mem_domain asmSem.lr asmSem.align asmSem.be asmSem.failed].
match goal with |- target_state_rel _ ?x _ -> target_state_rel _ ?y _ =>
replace y with x; [exact (fun H => H)|] end.
f_equal. rewrite Hbytes, LENGTH_app, LENGTH_FLAT_REPLICATE. fold ei sk. word_arith.
Qed.
End Padding.
End Qzed.

Module LabPrice.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm.
Import ReducedTypes Configuration ReducedEncoderCases.
Import Qzec Qzed.

(** Dynamic cost for one Lab transition. The next state keeps the compiler
    simulation invariant, so costs can be added on the path actually taken. *)
Section LabPrice.
Context {Ffi : Type}.
Definition lab_edge (weight : N) p code2 labs (s t : labSem.state 64 config Ffi) :=
forall (mc : machine_config 64 riscv_state RiscVProjection) a ms,
target mc = riscvTarget -> oracle_tie mc ms s ->
state_rel (mc,(code2,(labs,p))) s a ms ->
exists cost a' ms', cost <= weight /\
(forall k, targetSem.evaluate mc (ffi s) (k+cost) ms =
targetSem.evaluate (shift_interfer cost mc) (ffi t) k ms') /\
oracle_tie (shift_interfer cost mc) ms' t /\
state_rel (shift_interfer cost mc,(code2,(labs,p))) t a' ms'.

Definition layout_price code2 pc :=
(pos_val (a:=64) (pc+1) 0 code2 - pos_val pc 0 code2)/4.

Theorem inst_price p code2 labs (s1 : labSem.state 64 config Ffi) i bytes len :
clock s1 <> 0 -> asm_fetch s1 = SOME (Asm (Asmi (Inst i)) bytes len) ->
~ failed (asm_inst i s1) ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock (asm_inst i s1))).
Proof.
intros Hc Hf Hfail mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_Inst mc_conf s1 t1 code2 labs ffis p i bytes len
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (bytes' & He & Hbm & Hbm' & Hpv & Hok).
destruct (Inst_lemma mc_conf code2 labs p i s1 t1 ms1 ms1 bytes' (conj Hfail (conj R Hpv)))
as (Hfi & Hmi & _).
set (t1' := asm (Inst i) (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
assert (Hdis : ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes')).
{ apply (IMP_ffi_entry_pcs_disjoint_Asm s1 mc_conf code2 labs ffis (Asmi (Inst i)) bytes len p).
split; [exact (sr_code_similar R0)|]. split; [exact (sr_all_enc_ok R0)|].
split; [exact (asm_fetch_aux_of _ _ Hf)|]. split; [intros op re a0 E; discriminate E|].
split; [exact (sr_share_mem_domain_code_rel R0)|]. split; [exact Hbm'|].
split; [rewrite Hpv; apply N.add_comm|exact (sr_pc R0)]. }
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) (Inst i) t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split.
{ rewrite (sr_pc R0). apply (bytes_in_mem_IMP_memory _ (mem_domain s1) (asmSem.mem t1)).
- intros a0 Ha0. symmetry. apply Hmi, Ha0.
- exact Hbm'. }
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hfi|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros x E; discriminate E. }
destruct (asm_inst_consts i s1) as (Cpc & Ccode & Cclock & Cffi & Cio & Ciofp & Ccc & Cccfp & _).

exists l,t1',ms2. split.
- unfold layout_price; rewrite Hpv. apply N.div_le_lower_bound; lia.
- split.
+ intros k. lst_cbn. rewrite Cffi. exact (proj1 (Hl k)).
+ split.
* apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; assumption.
* apply state_rel_shift_interfer.
destruct (Inst_lemma mc_conf code2 labs p i s1 t1 ms1 ms2 bytes' (conj Hfail (conj R Hpv)))
as (_ & _ & Hsr).
apply Hsr. exact (proj1 (proj2 (proj2 (Hl 0)))).
Qed.

Theorem jumpreg_price p code2 labs (s1 : labSem.state 64 config Ffi) r1 bytes len l1 l2 x :
asm_fetch s1 = SOME (Asm (Asmi (JumpReg r1)) bytes len) ->
read_reg r1 s1 = Loc l1 l2 -> loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge 1 p code2 labs s1 (upd_pc x (dec_clock s1)).
Proof.
intros Hf Hr Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
assert (Hreg : asmSem.regs t1 r1 = (p + n2w (pos_val x 0 code2))%w).
{ pose proof (sr_regs R0 r1) as E. rewrite Hr in E. cbn [word_loc_val] in E.
rewrite (sr_loc_to_pc R0 _ _ _ Hx) in E. injection E as E. symmetry. exact E. }
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hok & Hbm & _ & _ & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| b bytes2 len2 |]; cbn in Hsim; try contradiction. subst b.
destruct Hok as (He & _ & Hasm_ok). cbn [cbw_to_asm] in He, Hasm_ok.
apply enc_with_nop_thm in He as [n Hb2]. cbn [line_bytes] in Hbm, Hdis.
rewrite Hb2 in Hbm, Hdis. apply bytes_in_memory_APPEND in Hbm as [Hbm _].
set (t1' := asm (JumpReg r1) (asmSem.pc t1 + n2w (LENGTH (encode cfg (JumpReg r1))))%w t1).
assert (Hal : aligned (asmSem.align t1) (asmSem.regs t1 r1) = true).
{ rewrite Hreg, (sr_t1_align R0). exact (state_rel_aligned_pos _ _ _ _ _ _ _ x R Henc). }
assert (Hft : ~ asmSem.failed t1').
{ unfold t1'. ast_cbn. rewrite Hal, (failed_false _ (sr_t1_failed R0)). cbn. discriminate. }
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (JumpReg r1) Et)
as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split.
{ apply (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _))). }
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hasm_ok]. }
fold cfg t1' in Hl.

exists l,t1',ms2. split; [exact bound|]. split; [intros k; exact (proj1 (Hl k))|].
split.
- apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
- apply state_rel_shift_interfer. unfold upd_pc.
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 x R).
+ exact (proj1 (proj2 (proj2 (Hl 0)))).
+ unfold t1'. ast_cbn. exact Hreg.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ reflexivity.
+ exact Hft.
Qed.







End LabPrice.
End LabPrice.

Module Qzef.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.


Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump.

Import ReducedTypes Configuration ReducedEncoderCases.
Import LabPrice Qzec Qzed.
Section ControlPrices.
Context {Ffi : Type}.
Theorem price_Jump p code2 labs (s1 : labSem.state 64 config Ffi) l1 l2 w bytes n x :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (Jump (Lab l1 l2)) w bytes n) ->
loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (upd_pc x (dec_clock s1)).
Proof.
intros Hc Hf Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_Jump mc_conf s1 t1 code2 labs ffis p (Lab l1 l2) w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
pose proof (sr_loc_to_pc R0 _ _ _ Hx) as Hll.
pose proof (lab_lookup_IMP _ _ _ _ Hll) as Hfp.
rewrite Hfp in Htt.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok get_label] in Hjok. rewrite Hll in Hjok. cbv zeta in Hjok.
destruct Hjok as (He2 & _ & _). cbn [lab_inst] in He2. rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (t1' := asm (asm.Jump tt) (asmSem.pc t1 + n2w (LENGTH (encode cfg (asm.Jump tt))))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (asm.Jump tt) Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
fold cfg t1' in Hl.
exists l,t1',ms2. split.
- unfold layout_price. cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout.
assert (length_enc : LENGTH (encode cfg (asm.Jump tt)) = 4 * LENGTH (riscv_target.riscv_ast (asm.Jump tt))).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. }
fold cfg in layout. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. unfold upd_pc.
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 x R).
* exact (proj1 (proj2 (proj2 (Hl 0)))).
* unfold t1'. ast_cbn. rewrite (sr_pc R0), Htt. word_ring.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* reflexivity.
* exact Hft.
Qed.

Theorem price_JumpCmp_true p code2 labs (s1 : labSem.state 64 config Ffi) cmp rr ri l1 l2 w bytes n x :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri (Lab l1 l2)) w bytes n) ->
wordSem.word_cmp cmp (read_reg rr s1) (labSem.reg_imm ri s1) = SOME true ->
loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (upd_pc x (dec_clock s1)).
Proof.
intros Hc Hf Hcmp Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
pose proof (word_cmp_lemma mc_conf code2 labs p s1 t1 ms1 cmp rr ri true (conj R Hcmp)) as Hcmp'.
destruct (IMP_bytes_in_memory_JumpCmp mc_conf s1 t1 code2 labs ffis p cmp rr ri (Lab l1 l2) w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
pose proof (sr_loc_to_pc R0 _ _ _ Hx) as Hll.
pose proof (lab_lookup_IMP _ _ _ _ Hll) as Hfp.
rewrite Hfp in Htt.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok get_label] in Hjok. rewrite Hll in Hjok. cbv zeta in Hjok.
destruct Hjok as (He2 & _ & _). cbn [lab_inst] in He2. rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (i := asm.JumpCmp cmp rr ri tt).
set (t1' := asm i (asmSem.pc t1 + n2w (LENGTH (encode cfg i)))%w t1).
assert (Ht1' : t1' = asmSem.upd_pc (asmSem.pc t1 + tt)%w t1).
{ unfold t1', i. cbn [asm]. rewrite <- Hcmp'. reflexivity. }
assert (Hft : ~ asmSem.failed t1') by (rewrite Ht1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) i Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
fold cfg t1' in Hl.
exists l,t1',ms2. split.
- unfold layout_price. cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout.
assert (length_enc : LENGTH (encode cfg i) = 4 * LENGTH (riscv_target.riscv_ast i)).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. }
fold cfg in layout. fold i in layout. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. unfold upd_pc.
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 x R);
[exact (proj1 (proj2 (proj2 (Hl 0))))|..|exact Hft]; rewrite Ht1'; ast_cbn; try reflexivity.
rewrite (sr_pc R0), Htt. word_ring.
Qed.

Theorem price_JumpCmp_false p code2 labs (s1 : labSem.state 64 config Ffi) cmp rr ri jt w bytes n :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jt) w bytes n) ->
wordSem.word_cmp cmp (read_reg rr s1) (labSem.reg_imm ri s1) = SOME false ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock s1)).
Proof.
intros Hc Hf Hcmp mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
pose proof (word_cmp_lemma mc_conf code2 labs p s1 t1 ms1 cmp rr ri false (conj R Hcmp)) as Hcmp'.
destruct (IMP_bytes_in_memory_JumpCmp_1 mc_conf s1 t1 code2 labs ffis p cmp rr ri jt w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & bytes' & Htt & He & Hbm & Hpv & Hok).
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & _ & _ & _ & _ & Hpv' & Hdis).
{ intros op re a0 bs l E. discriminate E. }
assert (Hlen : LENGTH (line_bytes j) = LENGTH bytes') by lia.
rewrite Hlen in Hdis.
set (i := asm.JumpCmp cmp rr ri tt).
set (t1' := asm i (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
assert (Ht1' : t1' = asmSem.upd_pc (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
{ unfold t1', i. cbn [asm]. rewrite <- Hcmp'. reflexivity. }
assert (Hft : ~ asmSem.failed t1') by (rewrite Ht1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) i t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split; [rewrite Ht1'; ast_cbn; rewrite (sr_pc R0); exact Hbm|].
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros y E; discriminate E. }
exists l,t1',ms2. split.
- unfold layout_price. rewrite Hpv. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. unfold inc_pc.
change (pc (dec_clock s1) + 1) with (pc s1 + 1).
apply (state_rel_pc_step mc_conf code2 labs p s1 t1 t1' ms1 ms2 (pc s1 + 1) R);
[exact (proj1 (proj2 (proj2 (Hl 0))))|..|exact Hft]; rewrite Ht1'; ast_cbn; try reflexivity.
rewrite (sr_pc R0), Hpv, <- WORD_ADD_ASSOC, word_add_n2w. reflexivity.
Qed.

Theorem price_LocValue p code2 labs (s1 : labSem.state 64 config Ffi) r l1 l2 w bytes n x :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (LocValue r (Lab l1 l2)) w bytes n) ->
loc_to_pc l1 l2 (code s1) = SOME x ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock (upd_reg r (Loc l1 l2) s1))).
Proof.
intros Hc Hf Hx mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_LocValue mc_conf s1 t1 code2 labs ffis p r l1 l2 w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & bytes' & Htt & He & Hbm & Hpv & Hok).
pose proof (sr_loc_to_pc R0 _ _ _ Hx) as Hll.
pose proof (lab_lookup_IMP _ _ _ _ Hll) as Hfp.
rewrite Hfp in Htt.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & _ & _ & _ & _ & Hpv' & Hdis).
{ intros op re a0 bs l E. discriminate E. }
assert (Hlen : LENGTH (line_bytes j) = LENGTH bytes') by lia.
rewrite Hlen in Hdis.
set (i := asm.Loc r tt).
set (t1' := asm i (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1', i; ast_cbn; exact (sr_t1_failed R0)).
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) i t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split; [unfold t1', i; ast_cbn; rewrite (sr_pc R0); exact Hbm|].
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros y E; discriminate E. }
exists l,t1',ms2. split.
- unfold layout_price. rewrite Hpv. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer.
apply (state_rel_inst_step mc_conf code2 labs p s1 _ t1 t1' ms1 ms2 R
(proj1 (proj2 (proj2 (Hl 0)))));
unfold t1', i; lst_cbn; ast_cbn; try reflexivity.
* exact (sr_s1_failed R0).
* exact Hft.
* rewrite (sr_pc R0), Hpv, <- WORD_ADD_ASSOC, word_add_n2w. reflexivity.
* exact (sr_fp_regs R0).
* intros r'. rewrite !APPLY_UPDATE_THM. destruct (decide (r = r')) as [<-|].
-- cbn [word_loc_val]. rewrite Hll, (sr_pc R0), Htt. f_equal. word_ring.
-- exact (sr_regs R0 r').
* intros a0 Ha. exact (proj2 (proj2 (sr_mem R0 a0 Ha))).
Qed.


Definition lab_finish budget p code2 labs (s : labSem.state 64 config Ffi) res io :=
forall (mc : machine_config 64 riscv_state RiscVProjection) a ms,
target mc = riscvTarget -> oracle_tie mc ms s ->
state_rel (mc,(code2,(labs,p))) s a ms ->
exists cost ms', cost <= budget /\ targetSem.evaluate mc (ffi s) cost ms = (res,(ms',io)).

Lemma finish_after_edge u v p code2 labs s t res io :
lab_edge u p code2 labs s t -> lab_finish v p code2 labs t res io ->
lab_finish (u+v) p code2 labs s res io.
Proof.
intros edge final mc a ms Et Ho R.
destruct (edge _ _ _ Et Ho R) as [l [a1 [ms1 [B [step [Ho1 R1]]]]]].
destruct (final (shift_interfer l mc) a1 ms1 Et Ho1 R1) as [k [ms' [C E]]].
exists (k+l),ms'; split; [lia|rewrite step; exact E].
Qed.

Theorem halt_price p code2 labs (s1 : labSem.state 64 config Ffi) w bytes n w0 :
asm_fetch s1 = SOME (LabAsm labLang.Halt w bytes n) ->
regs s1 (ptr_reg s1) = wordLang.Word w0 ->
lab_finish (1 + layout_price code2 (pc s1)) p code2 labs s1
(if bool_decide (w0 = n2w 0) then Halt Success else Halt Resource_limit_hit) (ffi s1).
Proof.
intros Hf Ep mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
assert (Ew0 : asmSem.regs t1 (ptr_reg s1) = w0).
{ pose proof (sr_regs R0 (ptr_reg s1)) as E. rewrite Ep in E. cbn [word_loc_val] in E.
injection E as E. auto. }
destruct (IMP_bytes_in_memory_Halt mc_conf s1 t1 code2 labs ffis p w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok] in Hjok. cbv zeta in Hjok. destruct Hjok as (He2 & _ & _).
rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (t1' := asm (asm.Jump tt) (asmSem.pc t1 + n2w (LENGTH (encode cfg (asm.Jump tt))))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (asm.Jump tt) Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
fold cfg t1' in Hl.
destruct (Hl 1) as (E1 & _ & Htsr & _).
pose proof Htsr as (_ & Hpc & _).
assert (Hpc' : get_pc mc_conf.(target) ms2 = mc_conf.(halt_pc)).
{ rewrite Hpc. unfold t1'. ast_cbn. rewrite (sr_pc R0), Htt, <- (sr_halt_pos R0), <- word_add_n2w.
word_ring. }
exists (1+l),ms2. split.
{ unfold layout_price. apply N.add_le_mono_l. apply N.div_le_lower_bound; [lia|].
cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout. fold cfg in layout.
assert (length_enc : LENGTH (encode cfg (asm.Jump tt)) = 4*LENGTH (riscv_target.riscv_ast (asm.Jump tt))).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. } lia. }
rewrite E1, targetSem.evaluate_eqn.
change (1 =? 0) with false; cbv iota. unfold targetSem.evaluate_body.
change (target (shift_interfer l mc_conf)) with (target mc_conf).
change (prog_addresses (shift_interfer l mc_conf)) with (prog_addresses mc_conf).
change (halt_pc (shift_interfer l mc_conf)) with (halt_pc mc_conf).
change (targetSem.ptr_reg (shift_interfer l mc_conf)) with (targetSem.ptr_reg mc_conf).
destruct (classical_dec _) as [Hin|_].
{ exfalso. rewrite Hpc' in Hin. apply (sr_halt_pc R0). exact (proj1 Hin). }
rewrite Hpc'. destruct (decide (halt_pc mc_conf = halt_pc mc_conf)) as [_|]; [|congruence].
rewrite (sr_ptr_reg R0), (reg_ok_tsr mc_conf t1' ms2 _ Htsr (sr_ptr_reg_ok R0)).
unfold t1'. ast_cbn. rewrite Ew0.
destruct (decide (w0 = n2w 0)) as [E|E].
- rewrite (proj2 (bool_decide_spec _) E). reflexivity.
- rewrite (bool_decide_false _ E). reflexivity.
Qed.
End ControlPrices.
End Qzef.

Module Qzf0.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.


Ltac mc_cbn :=
cbn [set_ffi_interfer set_next_interfer set_ccache_interfer shift_interfer
target prog_addresses shared_addresses ffi_entry_pcs ffi_names targetSem.ptr_reg
targetSem.len_reg targetSem.ptr2_reg targetSem.len2_reg ffi_interfer callee_saved_regs
next_interfer halt_pc ccache_pc ccache_interfer mmio_info] in *.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi.

Import Configuration ReducedEncoderCases.
Import LabPrice Qzef Qzec.
Section External.
Context {Ffi : Type}.
Theorem external_price p code2 labs tail res io (s1 : labSem.state 64 config Ffi) name w bytes n wl wp wl2 wp2 n1 n2 xb xb2 new_pc :
clock s1 <> 0 ->
asm_fetch s1 = SOME (LabAsm (CallFFI name) w bytes n) ->
regs s1 (len_reg s1) = Word wl -> regs s1 (ptr_reg s1) = Word wp ->
regs s1 (len2_reg s1) = Word wl2 -> regs s1 (ptr2_reg s1) = Word wp2 ->
regs s1 (link_reg s1) = Loc n1 n2 ->
read_bytearray wp (w2n wl) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)) = SOME xb ->
read_bytearray wp2 (w2n wl2) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)) = SOME xb2 ->
loc_to_pc n1 n2 (code s1) = SOME new_pc ->
(match call_FFI (ffi s1) (ExtCall name) xb xb2 with
| FFI_final outcome => res = Halt (FFI_outcome outcome) /\ io = ffi s1
| FFI_return new_ffi new_bytes =>
let new_io_regs := shift_seq 1 (io_regs s1) in
let new_io_fp_regs := shift_seq 1 (io_fp_regs s1) in
let new_m := write_bytearray wp2 new_bytes (mem s1) (mem_domain s1) (be s1) in
lab_finish tail p code2 labs (mk_state
(fun a0 => get_reg_value (io_regs s1 0 (ExtCall name) a0) (regs s1 a0) Word)
(fun n => io_fp_regs s1 0 n)
new_m (mem_domain s1) (shared_mem_domain s1) new_pc (be s1) new_ffi
new_io_regs (cc_regs s1) new_io_fp_regs (cc_fp_regs s1) (code s1)
(compile s1) (compile_oracle s1) (code_buffer s1) (clock s1 - 1) (failed s1)
(ptr_reg s1) (len_reg s1) (ptr2_reg s1) (len2_reg s1) (link_reg s1))
res io
end) ->
lab_finish (layout_price code2 (pc s1) + 1 + tail) p code2 labs s1 res io.
Proof.
intros Hc Hf Hl1 Hp1 Hl2 Hp2 Hlink Hxb Hxb2 Hnp continuation mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
(* registers of the source state in the target state *)
assert (Hreg : forall r w0, regs s1 r = Word w0 -> asmSem.regs t1 r = w0).
{ intros r w0 E. pose proof (sr_regs R0 r) as E'. rewrite E in E'. cbn [word_loc_val] in E'.
injection E' as E'. auto. }
assert (Hlinkv : asmSem.regs t1 (link_reg s1) = (p + n2w (pos_val new_pc 0 code2))%w).
{ pose proof (sr_regs R0 (link_reg s1)) as E. rewrite Hlink in E. cbn [word_loc_val] in E.
rewrite (sr_loc_to_pc R0 _ _ _ Hnp) in E. injection E as E. auto. }
(* the jump to the FFI entry point *)
destruct (IMP_bytes_in_memory_CallFFI mc_conf s1 t1 code2 labs ffis p name w bytes n
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (tt & enc & Htt & Henc' & Hbm & Hok). subst enc.
destruct (fetch_line mc_conf code2 labs p s1 t1 ms1 _ R Hf) as (j & Hsim & Hjok & _ & _ & layout & Hdis).
{ intros op re a0 bs l E. discriminate E. }
destruct j as [| | y w2 bytes2 len2]; cbn in Hsim; try contradiction. subst y.
cbn [line_ok] in Hjok. cbv zeta in Hjok. destruct Hjok as (He2 & _ & _).
fold ffis in He2. rewrite <- Htt in He2.
apply enc_with_nop_thm in He2 as [m Hb2]. cbn [line_bytes] in Hdis. rewrite Hb2 in Hdis.
set (t1' := asm (asm.Jump tt) (asmSem.pc t1 + n2w (LENGTH (encode cfg (asm.Jump tt))))%w t1).
assert (Hft : ~ asmSem.failed t1') by (unfold t1'; ast_cbn; exact (sr_t1_failed R0)).
destruct (encoded_evaluator_step mc_conf t1 ms1 (ffi s1) (asm.Jump tt) Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|].
split; [exact (ffi_entry_pcs_disjoint_LENGTH_shorter _ _ _ _ (conj Hdis (le_LENGTH_app _ _)))|].
split; [exact (sr_interference_ok R0)|].
split; [|exact (sr_tsr R0)].
unfold asm_step. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact (sr_lr R0)|].
split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hft|exact Hok]. }
assert (charge : l <= layout_price code2 (pc s1)).
{ unfold layout_price. apply N.div_le_lower_bound; [lia|].
cbn [line_bytes] in layout. rewrite Hb2,LENGTH_app in layout. fold cfg in layout.
assert (length_enc : LENGTH (encode cfg (asm.Jump tt)) = 4*LENGTH (riscv_target.riscv_ast (asm.Jump tt))).
{ unfold cfg; rewrite Et; apply riscv_targetProof.len_enc_ast. } lia. }
fold cfg t1' in Hl.
pose proof (proj1 (proj2 (proj2 (Hl 0)))) as Htsr.
pose proof (proj2 (proj2 (proj2 (Hl 0)))) as Hl0.
(* the FFI index *)
assert (Hmem : is_true (MEM (ExtCall name) mc_conf.(ffi_names))).
{ destruct (has_io_name_find_index (code s1) name (IMP_has_io_name s1 name w bytes n Hf)) as [y Hy].
assert (Hm : is_true (MEM (ExtCall name) (find_ffi_names (code s1)))).
{ destruct (MEM (ExtCall name) (find_ffi_names (code s1))) eqn:E; [reflexivity|].
exfalso. pose proof (proj1 (find_index_NOT_MEM (find_ffi_names (code s1)) (ExtCall name) 0)) as Hn.
rewrite Hn in Hy; [discriminate|rewrite E; discriminate]. }
pose proof (sr_ffi_names_subset R0) as Hsub. unfold list_subset, is_true in Hsub.
rewrite EVERY_Forall, List.Forall_forall in Hsub. apply Hsub.
apply filter_In. split; [apply MEM_In, Hm|]. apply bool_decide_spec. eauto. }
destruct (sr_mmio R0) as (i & Hi & Hmm).
assert (Hlt : get_ffi_index mc_conf.(ffi_names) (ExtCall name) < i)
by (apply (ffi_name_NOT_Mapped _ i (ExtCall name)); split; [exact Hi|split; [eauto|exact Hmem]]).
set (idx := get_ffi_index mc_conf.(ffi_names) (ExtCall name)) in *.
assert (Hidx : get_ffi_index ffis (ExtCall name) = idx).
{ clear -Hmem Hlt Hi. unfold ffis, idx, get_ffi_index in *. rewrite Hi. cbn [THE].
destruct (find_index_MEM mc_conf.(ffi_names) (ExtCall name) 0 Hmem) as (j & Hj & _ & _).
rewrite Hj in Hlt |- *. cbn [the] in Hlt |- *.
rewrite (find_index_TAKE _ _ _ _ Hj Hlt). reflexivity. }
rewrite Hidx in Htt.
destruct (sr_ffi_pos R0 (ExtCall name) i (conj Hmem (conj Hi Hlt))) as (_ & Hnotin & Hnh & Hnc & Hfind).
fold idx in Hnotin, Hnh, Hnc, Hfind.
assert (Hpc2 : get_pc mc_conf.(target) ms2 = (p - n2w ((3 + idx) * ffi_offset))%w).
{ pose proof Htsr as (_ & E & _). rewrite E. unfold t1'. ast_cbn.
rewrite (sr_pc R0), Htt, <- word_add_n2w. word_ring. }
assert (HEL : EL idx mc_conf.(ffi_names) = ExtCall name) by exact (EL_get_ffi_index_MEM _ _ Hmem).
assert (HAL : ALOOKUP mc_conf.(mmio_info) idx = NONE).
{ specialize (Hmm idx). destruct (decide (i <= idx < LENGTH mc_conf.(ffi_names))) as [[H1 _]|]; [lia|exact Hmm]. }
assert (Hbytes : forall ad, ad IN mc_conf.(prog_addresses) ->
get_byte mc_conf.(target) ms2 ad = asmSem.mem t1 ad).
{ intros ad Had. pose proof Htsr as (_ & _ & E & _). rewrite (sr_prog_addresses R0) in Had.
unfold t1' in E. ast_cbn. apply E. exact Had. }
assert (Hgr : forall r, reg_ok r cfg -> get_reg mc_conf.(target) ms2 r = asmSem.regs t1 r).
{ intros r Hr. rewrite (reg_ok_tsr mc_conf t1' ms2 r Htsr Hr). unfold t1'. ast_cbn. reflexivity. }
assert (Hread : read_ffi_bytearrays mc_conf ms2 = (SOME xb, SOME xb2)).
{ unfold read_ffi_bytearrays, read_ffi_bytearray.
rewrite (sr_ptr_reg R0), (sr_len_reg R0), (sr_ptr2_reg R0), (sr_len2_reg R0).
rewrite !Hgr by first [exact (sr_ptr_reg_ok R0)|exact (sr_len_reg_ok R0)|
exact (sr_ptr2_reg_ok R0)|exact (sr_len2_reg_ok R0)].
rewrite (Hreg _ _ Hl1), (Hreg _ _ Hp1), (Hreg _ _ Hl2), (Hreg _ _ Hp2).
assert (Ef : (fun ad => if classical_dec (ad IN mc_conf.(prog_addresses))
then SOME (get_byte mc_conf.(target) ms2 ad) else NONE) =
(fun ad => if classical_dec (ad IN mc_conf.(prog_addresses))
then SOME (asmSem.mem t1 ad) else NONE)).
{ apply functional_extensionality. intros ad. destruct (classical_dec _) as [Had|]; [|reflexivity].
rewrite Hbytes by exact Had. reflexivity. }
rewrite Ef.
rewrite (read_bytearray_state_rel mc_conf code2 labs p s1 t1 ms1 _ _ _ (conj R Hxb)).
rewrite (read_bytearray_state_rel mc_conf code2 labs p s1 t1 ms1 _ _ _ (conj R Hxb2)).
reflexivity. }
rewrite <- Hpc2 in Hnotin, Hnh, Hnc, Hfind.
assert (Hstep : forall K, K <> 0 ->
targetSem.evaluate (shift_interfer l mc_conf) (ffi s1) K ms2 =
match call_FFI (ffi s1) (ExtCall name) xb xb2 with
| FFI_final outcome => (Halt (FFI_outcome outcome), (ms2, ffi s1))
| FFI_return new_ffi new_bytes =>
targetSem.evaluate (set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) (shift_interfer l mc_conf))
new_ffi (K - 1) (mc_conf.(ffi_interfer) 0 (idx, (new_bytes, ms2)))
end).
{ intros K HK. exact (evaluate_ExtCall_step (shift_interfer l mc_conf) (ffi s1) K ms2 idx name xb xb2
HK Hnotin Hnh Hnc Hfind HEL HAL Hread). }
destruct (call_FFI (ffi s1) (ExtCall name) xb xb2) as [new_ffi new_bytes|outcome] eqn:Ecall.
- (* FFI_return *)
cbv zeta in continuation.
set (t1'' := asmSem.set_pc (p + n2w (pos_val new_pc 0 code2))%w
(asmSem.set_mem (asm_write_bytearray wp2 new_bytes (asmSem.mem t1))
(asmSem.set_fp_regs (fun n => io_fp_regs s1 0 n)
(asmSem.set_regs (fun a0 => get_reg_value (io_regs s1 0 (ExtCall name) a0)
(asmSem.regs t1 a0) I) t1)))).
set (ms3 := mc_conf.(ffi_interfer) 0 (idx, (new_bytes, ms2))).
assert (Hfn : forall k, find_next_interference mc_conf (ffi s1) (k + l) ms1 =
find_next_interference (shift_interfer l mc_conf) (ffi s1) k ms2)
by (intros k; exact (proj1 (proj2 (Hl k)))).
assert (HnotinD : get_pc mc_conf.(target) ms2 NOTIN mc_conf.(prog_addresses) DIFF set mc_conf.(ffi_entry_pcs))
by (intros [H1 _]; exact (Hnotin H1)).
destruct (oracle_tie_ExtCall_residues mc_conf ms1 s1 ms2 l idx name xb xb2 new_ffi new_bytes t1
(conj Ho (conj Hfn (conj HnotinD (conj Hnh (conj Hnc (conj Hfind (conj HEL
(conj HAL (conj Hread Ecall)))))))))) as [Eregs Efp].
assert (Htsr3 : target_state_rel mc_conf.(target) t1'' ms3).
{ assert (Hal : aligned (code_alignment cfg) (asmSem.regs t1 (link_reg s1)) = true).
{ rewrite Hlinkv. exact (state_rel_aligned_pos _ _ _ _ _ _ _ new_pc R Henc). }
assert (Ht1'eq : asmSem.set_pc (p - n2w ((3 + idx) * ffi_offset))%w t1 = t1').
{ unfold t1'. cbn [asm]. unfold asmSem.jump_to_offset, asmSem.upd_pc. f_equal.
rewrite (sr_pc R0), Htt, <- word_add_n2w. word_ring. }
assert (Ecall' : call_FFI (ffi s1) (EL idx mc_conf.(ffi_names)) xb xb2 = FFI_return new_ffi new_bytes)
by (rewrite HEL; exact Ecall).
assert (Htsr' : target_state_rel mc_conf.(target)
(asmSem.set_pc (p - n2w ((3 + idx) * ffi_offset))%w t1) ms2)
by (rewrite Ht1'eq; exact Htsr).
pose proof (sr_ffi R0 ms2 0 idx new_bytes t1 xb xb2 (ffi s1) new_ffi i
(conj Hi (conj Hlt (conj Hread (conj (RTC_REFL _ _) (conj Ecall'
(conj (sr_prog_addresses R0) (conj Htsr' Hal)))))))) as X.
cbv zeta in X.
rewrite <- Eregs, <- Efp, Hlinkv, (Hreg _ _ Hp2) in X. exact X. }
specialize (continuation (set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) (shift_interfer l mc_conf))
t1'' ms3 Et).
destruct continuation as [k [ms' [B E]]].
{ apply (oracle_tie_ffi_next (shift_interfer l mc_conf) ms2 s1 idx new_bytes ms2 ms3
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) (shift_interfer l mc_conf)) new_ffi).
split; [exact (oracle_tie_shift_interfer mc_conf ms1 s1 l ms2 (conj Ho Hfn))|].
split.
{ apply (next_interference_ExtCall (shift_interfer l mc_conf) ms2 idx name xb xb2 (ffi s1) new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact Hnh|]. split; [exact Hnc|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|]. split; [exact Hread|exact Ecall]. }
repeat split. }
{
apply (state_rel_CallFFI mc_conf code2 labs p s1 t1 ms1 ms3 l name wp2 wl2 n1 n2 new_pc xb2 new_ffi
new_bytes R Hp2 Hl2 Hlink Hnp Hxb2).
- exists (ExtCall name), xb, xb2, new_bytes. exact Ecall.
- pose proof (call_FFI_LENGTH _ _ _ _ _ _ Ecall) as E1.
pose proof (read_bytearray_LENGTH _ _ _ _ Hxb2) as E2. lia.
- exact Htsr3. }

exists ((k+1)+l),ms'. split; [lia|]. rewrite (proj1 (Hl (k+1))),Hstep by lia.
replace (k+1-1) with k by lia. exact E.
- destruct continuation as [-> ->]. exists (1+l),ms2. split; [lia|].
rewrite (proj1 (Hl 1)),Hstep by lia. reflexivity.
Qed.
End External.
End Qzf0.

Module Qzf1.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import Configuration ReducedEncoderCases.
Import Qzef.
Section SharedPrice.
Context {Ffi : Type}.
Theorem shared_price p code2 labs tail res s2 (s1 : labSem.state 64 config Ffi) m r ad bytes len :
clock s1 <> 0 ->
asm_fetch s1 = SOME (Asm (ShareMem m r ad) bytes len) ->
(forall s', clock s' < clock s1 -> code s' = code s1 -> labSem.evaluate s' = (res,s2) ->
lab_finish tail p code2 labs s' res (ffi s2)) ->
(match share_mem_op m r ad s1 with
| SOME (FFI_final outcome, s') => (Halt (FFI_outcome outcome), s')
| SOME (FFI_return _ _, s') =>
labSem.evaluate (set_io_fp_regs (shift_seq 1 (io_fp_regs s'))
(set_io_regs (shift_seq 1 (io_regs s')) s'))
| NONE => (Error, s1)
end) = (res, s2) ->
res <> Error ->
lab_finish (1+tail) p code2 labs s1 res (ffi s2).
Proof.
intros Hc Hf IH Hev Hres mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
destruct (IMP_bytes_in_memory_ShareMem mc_conf s1 t1 code2 labs ffis p m r ad bytes len
(conj (asm_fetch_aux_of _ _ Hf) (conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (sr_code_bytes R0)))))
as (bytes' & Hfa2 & He & Hbm & Hbm' & Hpv & Hok).
destruct (sr_mmio R0) as (i & Hi & _).
pose proof (sr_share_mem_domain_code_rel R0) as (D1 & D2 & D3 & D4).
destruct (D1 (pc s1) m r ad bytes' (LENGTH bytes') i (conj Hfa2 Hi)) as (index & Hle & Hfind & Hinfo).
destruct (get_memop_info m) as [name nb] eqn:Hgm.
destruct Hinfo as [HEL HAL].
destruct (memop_nb m name nb Hgm) as [Hnb1 Hnb2].
pose proof (sr_tsr R0) as Htsr. pose proof Htsr as (_ & Hpc1 & Hmem1 & Hregs1 & _).
rewrite (sr_pc R0) in Hpc1.
rewrite <- Hpc1 in Hfind.
pose proof (sr_share_mem_state_rel R0) as [S1 S2].
assert (Hidx : index < LENGTH mc_conf.(ffi_names)).
{ pose proof (find_index_LESS_LENGTH _ _ _ _ Hfind) as [_ H]. rewrite (sr_ffi_length R0). lia. }
destruct (S2 index i (conj Hi (conj Hidx Hle))) as [Hnh Hnc].
pose proof (find_index_EL _ _ _ _ Hfind) as Eidx. rewrite N.sub_0_r in Eidx.
rewrite Eidx in Hnh, Hnc.
assert (Hmemp : is_true (MEM (get_pc mc_conf.(target) ms1) mc_conf.(ffi_entry_pcs))).
{ destruct (MEM _ _) eqn:E; [reflexivity|]. exfalso.
pose proof (proj1 (find_index_NOT_MEM mc_conf.(ffi_entry_pcs) (get_pc mc_conf.(target) ms1) 0)) as X.
rewrite X in Hfind; [discriminate|rewrite E; discriminate]. }
destruct ad as [r0 off].
cbn [asm_ok inst_ok] in Hok. apply Bool.andb_true_iff in Hok as [Hok _].
apply Bool.andb_true_iff in Hok as [Hokr Hokr0].
assert (Hgr : forall q, reg_ok q cfg -> get_reg mc_conf.(target) ms1 q = asmSem.regs t1 q)
by (intros q Hq; exact (reg_ok_tsr mc_conf t1 ms1 q Htsr Hq)).
assert (Hreg : forall q w0, regs s1 q = Word w0 -> asmSem.regs t1 q = w0).
{ intros q w0 E. pose proof (sr_regs R0 q) as E'. rewrite E in E'. cbn [word_loc_val] in E'.
injection E' as E'. auto. }
assert (Hbytes_ms : bytes_in_memory (get_pc mc_conf.(target) ms1)
(encode cfg (Inst (Mem m r (Addr r0 off)))) (get_byte mc_conf.(target) ms1)
mc_conf.(prog_addresses)).
{ apply enc_with_nop_thm in He as [nn Hb]. rewrite Hb in Hbm. apply bytes_in_memory_APPEND in Hbm as [Hbm _].
rewrite Hpc1, (sr_prog_addresses R0).
apply (bytes_in_memory_eq_mem t1 mc_conf ms1). split; [|exact Hbm].
intros a0 Ha0. apply Hmem1, Ha0. }
(* one machine step at the FFI entry point *)
assert (Hstep : forall K, K <> 0 ->
targetSem.evaluate mc_conf (ffi s1) K ms1 =
targetSem.evaluate_body (fun mc ffi ms => targetSem.evaluate mc ffi (K - 1) ms) mc_conf (ffi s1) ms1)
by (intros K HK; rewrite targetSem.evaluate_eqn, (proj2 (N.eqb_neq _ _) HK); reflexivity).
assert (HnotinD : get_pc mc_conf.(target) ms1 NOTIN mc_conf.(prog_addresses) DIFF set mc_conf.(ffi_entry_pcs))
by (intros [_ H2]; apply H2, IN_set, MEM_In, Hmemp).
rewrite share_mem_op_split, Hgm in Hev.
destruct name.
- (* MappedRead *)
unfold share_mem_load, labSem.addr in Hev.
destruct (regs s1 r0) as [w0|] eqn:Er0; [|injection Hev as <- _; contradiction].
set (v := (w0 + off)%w) in *.
assert (Hv : (get_reg mc_conf.(target) ms1 r0 + off)%w = v)
by (unfold v; rewrite (Hgr _ Hokr0), (Hreg _ _ Er0); reflexivity).
destruct (if w2n nb =? 0 then _ else _) eqn:Econd; [|injection Hev as <- _; contradiction].
assert (Hcond : (if decide (nb = n2w 0) then w2n v MOD (dimindex 64 DIV 8) = 0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite (D4 : mc_conf.(shared_addresses) = shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct (decide (nb = n2w 0)) as [E0|E0].
- rewrite (proj2 (bool_decide_spec _) E0) in Econd.
apply Bool.andb_true_iff in Econd as [E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split; assumption.
- rewrite (bool_decide_false _ E0) in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3, Econd. }
rewrite Hnb1 in Hev.
destruct (call_FFI (ffi s1) (SharedMem MappedRead) [nb] (word_to_bytes v false)) as [new_ffi new_bytes|outcome] eqn:Ecall.
+ (* FFI_return *)
set (s1' := set_clock (clock s1 - 1) (set_pc (pc s1 + 1)
(set_regs ((r =+ Word (word_of_bytes false (n2w 0) new_bytes)) (regs s1))
(set_ffi new_ffi s1)))) in Hev.
set (s1'' := set_io_fp_regs (shift_seq 1 (io_fp_regs s1')) (set_io_regs (shift_seq 1 (io_regs s1')) s1')) in Hev.
set (ms3 := mc_conf.(ffi_interfer) 0 (index, (new_bytes, ms1))).
set (pc' := (p + n2w (pos_val (pc s1) 0 code2 + LENGTH bytes'))%w) in *.
set (t1'' := asmSem.set_regs
(fun n => if decide (n = r) then word_of_bytes false (n2w 0) new_bytes else asmSem.regs t1 n)
(asmSem.set_pc pc' t1)).
assert (Hvalid : is_valid_mapped_read (get_pc mc_conf.(target) ms1) nb (Addr r0 off) r pc'
mc_conf.(target) ms1 mc_conf.(prog_addresses))
by exact (memop_read_valid mc_conf.(target) ms1 _ m nb _ r (Addr r0 off) pc' Hgm Hbytes_ms).
assert (Htsr3 : target_state_rel mc_conf.(target) t1'' ms3).
{ assert (Htsr0 : target_state_rel mc_conf.(target)
(asmSem.set_pc (EL index mc_conf.(ffi_entry_pcs)) t1) ms1)
by (rewrite Eidx, Hpc1, <- (sr_pc R0), set_pc_same; exact Htsr).
destruct (S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target) ms1 r0 + off)%w
(ffi s1) new_ffi i
(conj Hi (conj Hle (conj Hidx (conj (RTC_REFL _ _) (conj HAL
(conj (sr_prog_addresses R0) (conj eq_refl Htsr0))))))))
as (op & Eop & X).
rewrite HEL in Eop. injection Eop as <-.
apply X. rewrite Hv. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|].
split; [exact Hvalid|]. exact Ecall. }
destruct (IH s1'' ltac:(unfold s1'', s1'; lst_cbn; lia) eq_refl Hev
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf)
t1'' ms3 Et) as (k' & ms' & bound & E).
{ apply (oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf) new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'', s1'; lst_cbn; repeat split].
apply (next_interference_SharedMem mc_conf ms1 index MappedRead nb r0 off r pc' (ffi s1) new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact (fun E => Hnh (eq_sym E))|].
split; [exact (fun E => Hnc (eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv; intros E0; destruct (decide (nb = n2w 0)); [exact (proj1 Hcond)|contradiction]|].
split; [rewrite Hv; exact (proj2 Hcond)|].
split; [intros _; split; [exact Hvalid|rewrite HEL, Hv; exact Ecall]|]. intros E0; discriminate E0. }
{
apply (state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);
unfold s1'', s1', t1''; lst_cbn; ast_cbn; try reflexivity; try exact Htsr3.
- exists (SharedMem MappedRead), [nb], (word_to_bytes v false), new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- intros q. rewrite APPLY_UPDATE_THM. destruct (decide (r = q)) as [<-|Hne].
+ destruct (decide (r = r)); [reflexivity|congruence].
+ destruct (decide (q = r)); [congruence|]. apply (sr_regs R0). }
assert (HK : 1+k' <> 0) by lia.
exists (1+k'),ms'. split; [lia|]. rewrite (Hstep _ HK). unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn]; [|exfalso; apply Hn; split; [exact (proj1 Hcond)|split; [exact (proj2 Hcond)|exact Hvalid]]].
rewrite Ecall. unfold apply_oracle.
unfold s1'', s1' in E. lst_cbn. replace (1+k'-1) with k' by lia. exact E.
+ (* FFI_final *)
injection Hev as <- <-. exists 1,ms1. split; [lia|]. rewrite (Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn].
2:{ exfalso. apply Hn. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|].
exact (memop_read_valid mc_conf.(target) ms1 _ m nb _ r (Addr r0 off) _ Hgm Hbytes_ms). }
rewrite Ecall. reflexivity.
- (* MappedWrite *)
unfold share_mem_store, labSem.addr in Hev.
destruct (regs s1 r) as [wr|] eqn:Er; [|injection Hev as <- _; contradiction].
destruct (regs s1 r0) as [w0|] eqn:Er0; [|injection Hev as <- _; contradiction].
set (v := (w0 + off)%w) in *.
assert (Hv : (get_reg mc_conf.(target) ms1 r0 + off)%w = v)
by (unfold v; rewrite (Hgr _ Hokr0), (Hreg _ _ Er0); reflexivity).
assert (Hwr : get_reg mc_conf.(target) ms1 r = wr) by (rewrite (Hgr _ Hokr); exact (Hreg _ _ Er)).
destruct (if w2n nb =? 0 then _ else _) eqn:Econd; [|injection Hev as <- _; contradiction].
assert (Hcond : (if decide (nb = n2w 0) then w2n v MOD (dimindex 64 DIV 8) = 0 else True) /\
v IN mc_conf.(shared_addresses)).
{ rewrite (D4 : mc_conf.(shared_addresses) = shared_mem_domain s1). rewrite Hnb2 in Econd.
destruct (decide (nb = n2w 0)) as [E0|E0].
- rewrite (proj2 (bool_decide_spec _) E0) in Econd.
apply Bool.andb_true_iff in Econd as [E1 E2]. apply N.eqb_eq in E1. apply bool_decide_spec in E2.
split; assumption.
- rewrite (bool_decide_false _ E0) in Econd. apply bool_decide_spec in Econd.
split; [exact Logic.I|]. apply D3, Econd. }
rewrite Hnb1, (memop_store_bytes m nb wr (sr_good_dimindex R0) Hgm) in Hev.
set (wbytes := (if decide (nb = n2w 0) then word_to_bytes wr false
else word_to_bytes_aux (w2n nb) wr false) ++ word_to_bytes v false) in Hev.
assert (Hvalid : forall pc0 : word 64, is_valid_mapped_write (get_pc mc_conf.(target) ms1) nb (Addr r0 off) r pc0
mc_conf.(target) ms1 mc_conf.(prog_addresses))
by (intros pc0; exact (memop_write_valid mc_conf.(target) ms1 _ m nb _ r (Addr r0 off) pc0 Hgm Hbytes_ms)).
destruct (call_FFI (ffi s1) (SharedMem MappedWrite) [nb] wbytes) as [new_ffi new_bytes|outcome] eqn:Ecall.
+ (* FFI_return *)
set (s1' := inc_pc (dec_clock (set_ffi new_ffi s1))) in Hev.
set (s1'' := set_io_fp_regs (shift_seq 1 (io_fp_regs s1')) (set_io_regs (shift_seq 1 (io_regs s1')) s1')) in Hev.
set (ms3 := mc_conf.(ffi_interfer) 0 (index, (new_bytes, ms1))).
set (pc' := (p + n2w (pos_val (pc s1) 0 code2 + LENGTH bytes'))%w) in *.
set (t1'' := asmSem.set_pc pc' t1).
assert (Ecall' : call_FFI (ffi s1) (SharedMem MappedWrite) [nb]
((let w := get_reg mc_conf.(target) ms1 r in
if decide (nb = n2w 0) then word_to_bytes w false
else word_to_bytes_aux (w2n nb) w false) ++
word_to_bytes (get_reg mc_conf.(target) ms1 r0 + off)%w false) =
FFI_return new_ffi new_bytes)
by (cbv zeta; rewrite Hwr, Hv; exact Ecall).
assert (Htsr3 : target_state_rel mc_conf.(target) t1'' ms3).
{ assert (Htsr0 : target_state_rel mc_conf.(target)
(asmSem.set_pc (EL index mc_conf.(ffi_entry_pcs)) t1) ms1)
by (rewrite Eidx, Hpc1, <- (sr_pc R0), set_pc_same; exact Htsr).
destruct (S1 ms1 0 index new_bytes t1 nb r0 off r pc' (get_reg mc_conf.(target) ms1 r0 + off)%w
(ffi s1) new_ffi i
(conj Hi (conj Hle (conj Hidx (conj (RTC_REFL _ _) (conj HAL
(conj (sr_prog_addresses R0) (conj eq_refl Htsr0))))))))
as (op & Eop & X).
rewrite HEL in Eop. injection Eop as <-.
apply X. rewrite Hv. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|].
split; [exact (Hvalid pc')|]. rewrite <- Hv. exact Ecall'. }
destruct (IH s1'' ltac:(unfold s1'', s1'; lst_cbn; lia) eq_refl Hev
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf)
t1'' ms3 Et) as (k' & ms' & bound & E).
{ apply (oracle_tie_ffi_next mc_conf ms1 s1 index new_bytes ms1 ms3
(set_ffi_interfer (shift_seq 1 mc_conf.(ffi_interfer)) mc_conf) new_ffi s1'').
split; [exact Ho|]. split; [|unfold s1'', s1'; lst_cbn; repeat split].
apply (next_interference_SharedMem mc_conf ms1 index MappedWrite nb r0 off r pc' (ffi s1) new_ffi new_bytes).
split; [exact HnotinD|]. split; [exact (fun E => Hnh (eq_sym E))|].
split; [exact (fun E => Hnc (eq_sym E))|]. split; [exact Hfind|].
split; [exact HEL|]. split; [exact HAL|].
split; [rewrite Hv; intros E0; destruct (decide (nb = n2w 0)); [exact (proj1 Hcond)|contradiction]|].
split; [rewrite Hv; exact (proj2 Hcond)|].
split; [intros E0; discriminate E0|].
intros _. split; [exact (Hvalid pc')|rewrite HEL; exact Ecall']. }
{
apply (state_rel_ffi_step mc_conf code2 labs p s1 s1'' t1 t1'' ms1 ms3 R);
unfold s1'', s1', t1''; lst_cbn; ast_cbn; try reflexivity; try exact Htsr3.
- exists (SharedMem MappedWrite), [nb], wbytes, new_bytes. exact Ecall.
- unfold pc'. rewrite Hpv. reflexivity.
- exact (sr_regs R0). }
assert (HK : 1+k' <> 0) by lia.
exists (1+k'),ms'. split; [lia|]. rewrite (Hstep _ HK). unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn];
[|exfalso; apply Hn; split; [exact (proj1 Hcond)|split; [exact (proj2 Hcond)|exact (Hvalid _)]]].
rewrite Hwr. cbv zeta in Ecall'. rewrite Hwr, Hv in Ecall'. rewrite Ecall'. unfold apply_oracle.
unfold s1'', s1' in E. lst_cbn. replace (1+k'-1) with k' by lia. exact E.
+ (* FFI_final *)
injection Hev as <- <-. exists 1,ms1. split; [lia|]. rewrite (Hstep 1 ltac:(lia)).
unfold targetSem.evaluate_body.
destruct (classical_dec _) as [Hin|_]; [exfalso; exact (HnotinD Hin)|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(halt_pc))) as [Eh|_];
[exfalso; exact (Hnh (eq_sym Eh))|].
destruct (decide (get_pc mc_conf.(target) ms1 = mc_conf.(ccache_pc))) as [Ecc|_];
[exfalso; exact (Hnc (eq_sym Ecc))|].
rewrite Hfind, HEL, HAL. cbv zeta. rewrite Hv.
destruct (classical_dec _) as [_|Hn].
2:{ exfalso. apply Hn. split; [exact (proj1 Hcond)|]. split; [exact (proj2 Hcond)|exact (Hvalid _)]. }
rewrite Hwr. unfold wbytes in Ecall. rewrite Ecall. reflexivity.
Qed.

End SharedPrice.
End Qzf1.

Module Qzf2.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm.
Import ReducedTypes Configuration ReducedEncoderCases.
Import LabPrice Qzec Qzed.
Import wordLang (Word).

Section BufferPrice.
Context {Ffi : Type}.
Theorem buffer_price p code2 labs (s1 : labSem.state 64 config Ffi) r1 r2 bytes len w1 w2 new_cb :
clock s1 <> 0 ->
asm_fetch s1 = SOME (Asm (Cbw r1 r2) bytes len) ->
read_reg r1 s1 = Word w1 -> read_reg r2 s1 = Word w2 ->
wordSem.buffer_write (code_buffer s1) w1 (w2w w2) = SOME new_cb ->
lab_edge (layout_price code2 (pc s1)) p code2 labs s1 (inc_pc (dec_clock (set_code_buffer new_cb s1))).
Proof.
intros Hc Hf Hr1 Hr2 Hbw mc_conf t1 ms1 Et Ho R.
assert (Henc : encoder_correct mc_conf.(target)) by (rewrite Et; exact reduced_riscv_encoder_correct).
pose proof R as R0. apply state_rel_iff in R0.
set (cfg := asmProps.config mc_conf.(target)) in *.
set (ffis := TAKE (THE (mmio_pcs_min_index mc_conf.(ffi_names))) mc_conf.(ffi_names)).
assert (Et1 : asmSem.regs t1 r1 = w1).
{ pose proof (sr_regs R0 r1) as E. rewrite Hr1 in E. cbn [word_loc_val] in E. injection E as E. auto. }
assert (Et2 : asmSem.regs t1 r2 = w2).
{ pose proof (sr_regs R0 r2) as E. rewrite Hr2 in E. cbn [word_loc_val] in E. injection E as E. auto. }
set (cb := code_buffer s1) in *.
unfold wordSem.buffer_write in Hbw.
destruct (bool_decide _ && _) eqn:Ebw; [|discriminate]. injection Hbw as <-.
apply Bool.andb_true_iff in Ebw as [Ew1 Hsp]. apply bool_decide_spec in Ew1. apply N.ltb_lt in Hsp.
assert (Hw1 : w1 = (position cb + n2w (LENGTH (buffer_buffer cb) + 0))%w).
{ rewrite <- Ew1, N.add_0_r. replace (dimindex 8 DIV 8) with 1 by reflexivity. word_ring. }
destruct (sr_cb_space R0 0 Hsp) as [Hw1d Hw1s]. fold cb in Hw1d, Hw1s. rewrite <- Hw1 in Hw1d, Hw1s.
destruct (store8_fields t1 r1 r2 ltac:(rewrite Et1; exact Hw1d))
as (Fm & Fr & Ffp & Ff & Fdm & Fbe & Fal & Flr).
rewrite Et1, Et2 in Fm.
destruct (IMP_bytes_in_memory_Cbw mc_conf s1 t1 code2 labs ffis p r1 r2 bytes len
(conj (sr_code_similar R0) (conj (sr_all_enc_ok R0) (conj (sr_code_bytes R0) Hf))))
as (bytes' & He & Hbm & Hbm' & Hpv & Hok).
set (jj := Mem Store8 r2 (Addr r1 (n2w 0) : asm.addr 64)) in *.
set (t1' := asm (Inst jj) (asmSem.pc t1 + n2w (LENGTH bytes'))%w t1).
pose proof (pos_val_bound (pc s1 + 1) 0 code2 cfg labs ffis 0 (sr_all_enc_ok R0)) as Hpb.
pose proof (sr_cb_bound R0) as Hcbb. fold cb in Hcbb.
pose proof (sr_cb_position R0) as Hcbp. fold cb in Hcbp.
assert (Hw1p : w1 = (p + n2w (LENGTH (prog_to_bytes code2) + LENGTH (buffer_buffer cb)))%w).
{ rewrite Hw1, Hcbp, N.add_0_r, <- word_add_n2w. word_ring. }
assert (Hne : forall n, n < LENGTH bytes' -> (asmSem.pc t1 + n2w n)%w <> w1).
{ intros n Hn E. rewrite (sr_pc R0), Hw1p, <- WORD_ADD_ASSOC, word_add_n2w in E.
apply add_n2w_inj in E; lia. }
assert (Hfail' : ~ asmSem.failed t1').
{ unfold t1'. ast_cbn. rewrite Ff. exact (sr_t1_failed R0). }
assert (Hdis : ffi_entry_pcs_disjoint mc_conf t1 (LENGTH bytes')).
{ apply (IMP_ffi_entry_pcs_disjoint_Asm s1 mc_conf code2 labs ffis (Cbw r1 r2) bytes len p).
split; [exact (sr_code_similar R0)|]. split; [exact (sr_all_enc_ok R0)|].
split; [exact (asm_fetch_aux_of _ _ Hf)|]. split; [intros op re a0 E; discriminate E|].
split; [exact (sr_share_mem_domain_code_rel R0)|]. split; [exact Hbm'|].
split; [rewrite Hpv; apply N.add_comm|exact (sr_pc R0)]. }
destruct (priced_padded_instruction mc_conf t1 ms1 (ffi s1) (Inst jj) t1' bytes' Et) as (l & ms2 & bound & Hl).
{ split; [exact Henc|]. split; [exact (sr_prog_addresses R0)|]. split; [exact Hdis|].
split; [exact (sr_interference_ok R0)|].
split.
{ rewrite (sr_pc R0). apply (bytes_in_memory_change_mem _ _ (asmSem.mem t1)). split; [exact Hbm|].
intros n Hn. unfold t1'. ast_cbn. rewrite Fm, APPLY_UPDATE_THM.
destruct (decide (w1 = (p + n2w (pos_val (pc s1) 0 code2) + n2w n)%w)) as [E|]; [|reflexivity].
exfalso. apply (Hne n Hn). rewrite (sr_pc R0). symmetry. exact E. }
split.
{ unfold asm_step_nop. split; [rewrite (sr_pc R0); exact Hbm|]. split; [exact He|].
split; [exact (sr_lr R0)|]. split; [exact (sr_t1_be R0)|]. split; [exact (sr_t1_align R0)|].
split; [reflexivity|]. split; [exact Hfail'|exact Hok]. }
split; [reflexivity|]. split; [exact (sr_tsr R0)|]. intros x E; discriminate E. }
exists l,t1',ms2. split.
- unfold layout_price; rewrite Hpv. apply N.div_le_lower_bound; lia.
- split; [intros k; exact (proj1 (Hl k))|]. split.
+ apply (oracle_tie_step_same mc_conf ms1 s1); [exact Ho|intros k; exact (proj1 (proj2 (Hl k)))|..];
lst_cbn; reflexivity.
+ apply state_rel_shift_interfer. apply state_rel_iff.
pose proof (proj1 (proj2 (proj2 (Hl 0)))) as Htsr.
pose proof (sr_mem R0) as Smem. pose proof (sr_cb_space R0) as Scbs.
pose proof (sr_cb_ffi_entry R0) as Sffe. pose proof (sr_pc R0) as Spc.
destruct R0. constructor; lst_cbn; unfold t1'; ast_cbn;
rewrite ?Fr, ?Ffp, ?Fdm, ?Fbe, ?Fal, ?Flr; try assumption.
all: cbn [position buffer_buffer space_left wordSem.position wordSem.buffer_buffer wordSem.space_left].
* intros a0 Ha. destruct (Smem a0 Ha) as (H1 & H2 & H3).
split; [exact H1|split; [exact H2|]]. rewrite Fm, APPLY_UPDATE_THM.
destruct (decide (w1 = a0)) as [<-|]; [exfalso; exact (Hw1s H2)|exact H3].
* intros n Hn. cbv zeta in Scbs. rewrite LENGTH_app. change (LENGTH [w2w w2 : word8]) with 1.
replace (LENGTH (buffer_buffer cb) + 1 + n) with (LENGTH (buffer_buffer cb) + (n + 1)) by lia.
apply Scbs. cbn [wordSem.space_left] in Hn. unfold cb in *. lia.
* assert (Fm' : asmSem.mem (inst jj t1) = (w1 =+ w2w w2) (asmSem.mem t1))
by (apply functional_extensionality; exact Fm).
rewrite Fm'. apply bytes_in_mem_UPDATE. split; [|assumption].
intros n Hn E. rewrite Hw1p in E. apply add_n2w_inj in E; lia.
* assert (Fm' : asmSem.mem (inst jj t1) = (w1 =+ w2w w2) (asmSem.mem t1))
by (apply functional_extensionality; exact Fm).
rewrite Fm'. apply bytes_in_mem_APPEND. split.
-- apply bytes_in_mem_UPDATE. split; [|assumption].
intros n Hn E. rewrite Hw1 in E. apply add_n2w_inj in E; lia.
-- cbn [bytes_in_mem]. rewrite <- (N.add_0_r (LENGTH (buffer_buffer cb))), <- Hw1.
split; [exact Hw1d|]. split; [exact Hw1s|]. split; [|exact Logic.I].
rewrite APPLY_UPDATE_THM. destruct (decide (w1 = w1)); [reflexivity|congruence].
* rewrite LENGTH_app. change (LENGTH [w2w w2 : word8]) with 1. lia.
* intros bn Hbn. apply Sffe. cbn [wordSem.space_left wordSem.buffer_buffer] in Hbn. unfold cb in *. rewrite LENGTH_app in Hbn. change (LENGTH [w2w w2 : word8]) with 1 in Hbn. lia.
* rewrite Spc, Hpv, <- WORD_ADD_ASSOC, word_add_n2w. reflexivity.
Qed.

End BufferPrice.
End Qzf2.

Module Qzf3.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Section BoundedLab.
Context {Ffi : Type}.

Lemma finish_weaken k k' p code2 labs (s : labSem.state 64 config Ffi) res io :
k <= k' -> lab_finish k p code2 labs s res io -> lab_finish k' p code2 labs s res io.
Proof.
intros L H mc t ms Et Ho R. destruct (H mc t ms Et Ho R) as [n [ms2 [B E]]].
exists n,ms2; split; [lia|exact E].
Qed.

(** The installed guest is static. Each fetched line has a target layout
    price, with one extra dispatch available for halt or an external call. *)
Definition lab_limits (source target_code : labLang.prog 64) width :=
forall s : labSem.state 64 config Ffi, code s = source ->
forall line, asm_fetch s = Some line ->
1 + layout_price target_code (pc s) <= width /\
match line with LabAsm Install _ _ _ => False | _ => True end.

Ltac lab_error H R := injection H as <- _; exfalso; apply R; reflexivity.

Lemma lab_clock_nonincreasing (s : labSem.state 64 config Ffi) res t :
labSem.evaluate s = (res,t) -> clock t <= clock s.
Proof.
revert res t. induction s as [s IH] using evaluate_clock_ind. intros res t H.
rewrite labSem.evaluate_def in H.
repeat (match type of H with context [match ?x with _ => _ end] => let E := fresh in destruct x eqn:E end; cbn beta iota zeta in H).
all: try (injection H as _ <-; try match goal with
E : share_mem_op _ _ _ _ = SOME (FFI_final _, _) |- _ =>
apply share_mem_op_final in E; subst end; apply N.le_refl).
all: match type of H with labSem.evaluate ?u = _ =>
assert (D : clock u < clock s) by (repeat match goal with
| E : (clock _ =? 0) = false |- _ => apply N.eqb_neq in E
| E : share_mem_op _ _ _ _ = SOME (FFI_return _ _, _) |- _ => apply share_mem_op_clock in E end;
lst_cbn; rewrite ?asm_inst_clock; lia);
specialize (IH u D res t H); lia end.
Qed.

Theorem layout_spent_bound p target_code labs source width
(limits : lab_limits source target_code width) :
forall (s : labSem.state 64 config Ffi) res t,
code s = source -> labSem.evaluate s = (res,t) -> res <> Error ->
lab_finish (width*(N.min (clock s) (1+clock s-clock t))) p target_code labs s res (ffi t).
Proof.
intros s1. remember (clock s1) as n eqn:E. revert s1 E.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s1 E res t code_ok Hev Hres.
assert (recur : forall s', clock s' < clock s1 -> code s' = code s1 ->
labSem.evaluate s' = (res,t) ->
lab_finish (width*(N.min (clock s1-1) (clock s1-clock t))) p target_code labs s' res (ffi t)).
{ intros s' D C V. eapply finish_weaken; [|apply (IH (clock s') ltac:(lia) s' eq_refl res t
(eq_trans C code_ok) V Hres)]. apply N.mul_le_mono_l. pose proof (lab_clock_nonincreasing _ _ _ V). lia. }
clear IH. subst n.
pose proof (lab_clock_nonincreasing _ _ _ Hev) as leftover.
rewrite labSem.evaluate_def in Hev.
destruct (N.eqb_spec (clock s1) 0) as [Hc0|Hc].
{ injection Hev as <- <-. intros mc a ms Et Ho R. exists 0,ms. split; [lia|].
rewrite targetSem.evaluate_eqn; reflexivity. }
destruct (asm_fetch s1) as [line|] eqn:Hf; [|lab_error Hev Hres].
destruct (limits _ code_ok _ Hf) as [B static].
assert (budget : width + width*(N.min (clock s1-1) (clock s1-clock t)) = width*(N.min (clock s1) (1+clock s1-clock t))).
{ rewrite <- (N.mul_1_r width) at 1. rewrite <- N.mul_add_distr_l.
f_equal; lia. }
Ltac cost_edge rec H budget_eq edge :=
eapply finish_weaken; [|eapply finish_after_edge; [exact edge|eapply rec; [| |exact H]]];
[rewrite <- budget_eq; apply N.add_le_mono_r; lia|lst_cbn; lia|reflexivity].
destruct line as [k1 k2 l | b bytes len | x w bytes len].
- lab_error Hev Hres.
- destruct b as [i|r1 r2|m r ad].
+ destruct i as [i|w0|cmp0 rr ri w0|w0|r|r w0]; try (lab_error Hev Hres).
* cbv zeta in Hev. destruct (failed (asm_inst i s1)) eqn:Efl; [lab_error Hev Hres|].
destruct (asm_inst_consts i s1) as [_ [Ccode [Cclock _]]].
eapply finish_weaken; [|eapply finish_after_edge; [apply (inst_price _ _ _ _ _ _ _ Hc Hf ltac:(rewrite Efl; discriminate))|]].
-- rewrite <- budget; apply N.add_le_mono_r; lia.
-- eapply recur; [lst_cbn; rewrite Cclock; lia|lst_cbn; exact Ccode|exact Hev].
* destruct (regs s1 r) as [w1|n1 n2] eqn:Er; [lab_error Hev Hres|].
destruct (loc_to_pc n1 n2 (code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
cost_edge recur Hev budget (jumpreg_price p target_code labs _ _ _ _ _ _ _ Hf Er Ex).
+ destruct (regs s1 r1) as [w1|] eqn:Er1; [|lab_error Hev Hres].
destruct (regs s1 r2) as [w2|] eqn:Er2; [|lab_error Hev Hres].
destruct (wordSem.buffer_write (code_buffer s1) w1 (w2w w2)) as [cb|] eqn:Cb; [|lab_error Hev Hres].
cost_edge recur Hev budget (buffer_price p target_code labs _ _ _ _ _ _ _ _ Hc Hf Er1 Er2 Cb).
+ eapply finish_weaken; [|eapply (shared_price _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf recur Hev Hres)].
rewrite <- budget; apply N.add_le_mono_r; lia.
- destruct x as [[l1 l2]|cmp rr ri [l1 l2]|lab|r [l1 l2]|name| |].
+ cbn [get_pc_value] in Hev. destruct (loc_to_pc l1 l2 (code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
cost_edge recur Hev budget (price_Jump p target_code labs _ _ _ _ _ _ _ Hc Hf Ex).
+ destruct (wordSem.word_cmp cmp (regs s1 rr) (labSem.reg_imm ri s1)) as [[|]|] eqn:Ec; [| |lab_error Hev Hres].
* cbn [get_pc_value] in Hev. destruct (loc_to_pc l1 l2 (code s1)) as [x|] eqn:Ex; [|lab_error Hev Hres].
cost_edge recur Hev budget (price_JumpCmp_true p target_code labs _ _ _ _ _ _ _ _ _ _ Hc Hf Ec Ex).
* cost_edge recur Hev budget (price_JumpCmp_false p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ec).
+ intros mc a ms Et Ho R. exfalso. exact (cc_Call _ _ _ _ _ Hf _ _ _ _ _ _ R).
+ cbn [get_pc_value lab_to_loc] in Hev. destruct (loc_to_pc l1 l2 (code s1)) as [x|] eqn:Ex.
* rewrite (bool_decide_false (SOME x = NONE)) in Hev by discriminate. cbv zeta in Hev.
cost_edge recur Hev budget (price_LocValue p target_code labs _ _ _ _ _ _ _ _ Hc Hf Ex).
* rewrite (proj2 (bool_decide_spec (NONE = @NONE N)) eq_refl) in Hev. lab_error Hev Hres.
+ (* CallFFI *)
destruct (regs s1 (len_reg s1)) as [wl|] eqn:El1; [|lab_error Hev Hres].
destruct (regs s1 (ptr_reg s1)) as [wp|] eqn:Ep1; [|lab_error Hev Hres].
destruct (regs s1 (len2_reg s1)) as [wl2|] eqn:El2; [|lab_error Hev Hres].
destruct (regs s1 (ptr2_reg s1)) as [wp2|] eqn:Ep2; [|lab_error Hev Hres].
destruct (regs s1 (link_reg s1)) as [wlk|n1 n2] eqn:Elk; [lab_error Hev Hres|].
destruct (read_bytearray wp (w2n wl) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)))
as [xb|] eqn:Exb; [|lab_error Hev Hres].
destruct (read_bytearray wp2 (w2n wl2) (mem_load_byte_aux (mem s1) (mem_domain s1) (be s1)))
as [xb2|] eqn:Exb2; [|lab_error Hev Hres].
destruct (loc_to_pc n1 n2 (code s1)) as [new_pc|] eqn:Enp; [|lab_error Hev Hres].

eapply finish_weaken; [|apply (external_price _ _ _ (width*(N.min (clock s1-1) (clock s1-clock t))) res (ffi t) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hf El1 Ep1 El2 Ep2 Elk Exb Exb2 Enp)].
* rewrite <- budget. apply N.add_le_mono_r; lia.
* destruct (call_FFI (ffi s1) (ExtCall name) xb xb2) as [io bs|outcome].
-- eapply recur; [cbn [clock]; lia|reflexivity|exact Hev].
-- injection Hev as <- <-. auto.
+ contradiction.
+ destruct (regs s1 (ptr_reg s1)) as [v|] eqn:Ev; [|lab_error Hev Hres].
destruct (bool_decide (v = n2w 0)) eqn:zero; injection Hev as <- <-;
pose proof (halt_price p target_code labs s1 _ _ _ _ Hf Ev) as endprice;
rewrite zero in endprice; exact (finish_weaken (1 + layout_price target_code (pc s1)) (width*(N.min (clock s1) (1+clock s1-clock s1))) _ _ _ _ _ _ ltac:(rewrite <- budget; eapply N.le_trans; [exact B|apply N.le_add_r]) endprice).
Qed.



End BoundedLab.
End Qzf3.

Module Qzf4.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Import Qzf3.

(** Traverse the layout backwards. The first component counts bytes before
    the first executable line. They are paid by the preceding fall-through
    instruction, even when the labels belong to the next section. *)
Definition extend_layout (line : labLang.line 64) (tail : N*N) :=
if is_Label line then (line_length line + fst tail, snd tail)
else (0, N.max (line_length line + fst tail) (snd tail)).
Definition layout_summary (code : labLang.prog 64) :=
fold_right (fun section tail => match section with Section_ _ lines =>
fold_right extend_layout tail lines end) (0,0) code.

Lemma layout_summary_sound code :
(forall base, pos_val 0 base code = base + fst (layout_summary code)) /\
(forall base i, pos_val (i+1) base code <= pos_val i base code + snd (layout_summary code)).
Proof.
induction code as [|[k lines] rest IH]; [change ((forall base : N, base = base+0) /\ (forall base i : N, base <= base+0)); split; intros; lia|].
induction lines as [|line lines IHlines]; [exact IH|].
destruct IHlines as [zero step].
change (layout_summary (Section_ k (line::lines)::rest)) with
(extend_layout line (layout_summary (Section_ k lines::rest))).
unfold extend_layout. destruct (is_Label line) eqn:L.
- split; intros; rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
+ rewrite zero; cbn [fst]; lia.
+ apply step.
- split.
+ intro base. rewrite (proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
change (base = base+0); lia.
+ intros base i. rewrite !(proj2 (proj2 (pos_val_def _ _ _ _ _ _))),L.
rewrite (proj2 (N.eqb_neq (i+1) 0)) by lia.
replace (i+1-1) with i by lia. cbn [snd].
destruct (N.eqb_spec i 0) as [->|NZ].
* rewrite zero. pose proof (N.le_max_l (line_length line + fst (layout_summary (Section_ k lines::rest)))
(snd (layout_summary (Section_ k lines::rest)))). lia.
* specialize (step (base+line_length line) (i-1)).
replace (i-1+1) with i in step by lia.
eapply N.le_trans; [exact step|apply N.add_le_mono_l,N.le_max_r].
Qed.









Definition reflected_lab_width target_code := 1 + snd (layout_summary target_code)/4.
End Qzf4.

Module Qzf5.
(** Actual finite bootstrap trace with FFI guards at every executed edge. *)
Import Base.
Import NArith Lia.
Import words.
Import lemmas.
Import list.
Import list_to_set.
Import pred_set.
Import relation.
Import asm asmSem asmProps.

Import targetSem targetProps.
Import ffi.
Import Basic.
Import Parameters SubmissionModel BaselineArtifactLayout.
Import ReducedTypes Configuration.
Import Metadata Submission SubmissionFacts BootstrapMemory BootstrapProgram BootstrapPrefix BootstrapSteps BootstrapCopyLoop BootstrapCopyInvariant BootstrapCopyChecked BootstrapCodeFacts BootstrapTail BootstrapEvaluator BootstrapInitialRelation BootstrapComposition.
Open Scope N_scope.

Import BootstrapFfiTrace.
Import Qzeb Qzec.
Local Opaque after copyState copyIteration.
Fixpoint native_cost (instructions : list (asm.asm 64)) : N :=
match instructions with
| [] => 0
| i::rest => LENGTH (riscv_target.riscv_ast i) + native_cost rest
end.

Section Trace.
Context {F} (io : ffi_state F).
Let mc := machineConfig baselineSubmission.
Definition priced_trace budget s t := forall ms,
prog_addresses mc = mem_domain s -> target_state_rel riscvTarget s ms ->
exists cost ms2, cost <= budget /\ ClockShift mc io cost ms ms2 /\
target_state_rel riscvTarget t ms2 /\ prog_addresses mc = mem_domain t.


Lemma trace_zero s : priced_trace 0 s s.
Proof.
intros ms D R. exists 0,ms. split; [lia|].
split; [apply clock_shift_reflexive|auto].
Qed.
Lemma trace_join p q s m t :
priced_trace p s m -> priced_trace q m t -> priced_trace (p+q) s t.
Proof.
intros first rest ms D R. destruct (first ms D R) as [a [m1 [A [S1 [R1 D1]]]]].
destruct (rest m1 D1 R1) as [b [m2 [B [S2 T]]]].
exists (b+a),m2. split; [lia|]. split; [eapply clock_shift_compose; eassumption|exact T].
Qed.
Lemma checked_cost instructions s :
Checked instructions s -> SafeCode instructions s ->
priced_trace (native_cost instructions) s (runCode instructions s).
Proof.
revert s; induction instructions as [|i rest IH]; intros s C S; [apply trace_zero|].
destruct C as [step C]. destruct S as [range S]. cbn [native_cost runCode].
eapply trace_join with (m:=after s i); [|exact (IH _ C S)].
intros ms D R. destruct (priced_evaluator io s ms i D (bootstrap_range_ffi _ _ range)
step R) as [cost [ms2 [bound [shift rel]]]].
exists cost,ms2; split; [exact bound|]. split; [exact shift|].
split; [exact rel|]. rewrite tail_after_mem_domain; exact D.
Qed.

Lemma copy_cost k : k <= 4606 ->
priced_trace (5*k) copyEntryAsm (copyState k).
Proof.
induction k using N.peano_ind; intro K.
- rewrite copy_state_zero. apply trace_zero.
- rewrite copy_state_successor,copy_iteration_run.
replace (5*N.succ k) with (5*k + native_cost copyLoopCode)
by (change (native_cost copyLoopCode) with 5; lia).
eapply trace_join; [apply IHk; lia|]. apply checked_cost.
+ apply copy_body_state_checked; lia.
+ apply copy_safe_code with (k:=k); [lia|apply copy_control_all; lia].
Qed.
Lemma bootstrap_cost : priced_trace bootstrapSteps initialAsm bootstrapEndpoint.
Proof.
change bootstrapSteps with (native_cost prefixCode + (5*4606 + native_cost tailCode)).
eapply trace_join with (m:=copyEntryAsm).
- rewrite <- prefix_endpoint; apply checked_cost; [exact prefix_checked|apply prefix_safe_code; reflexivity].
- eapply trace_join with (m:=copyState 4606); [apply copy_cost; lia|].
unfold bootstrapEndpoint. apply checked_cost.
+ apply tail_checked.
* exact (copy_pc 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_endian 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_domain 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_link 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_alignment 4606 _ (copy_control_all 4606 ltac:(lia))).
* exact (copy_failed 4606 _ (copy_control_all 4606 ltac:(lia))).
* apply copy_control_code with (k:=4606); [lia|apply copy_bytes_all; lia].
+ apply tail_safe_code; exact (copy_pc 4606 _ (copy_control_all 4606 ltac:(lia))).
Qed.
End Trace.

Theorem initial_bootstrap_price {F} input (io : ffi_state F) :
exists cost ms, cost <= 23077 /\
ClockShift (machineConfig baselineSubmission) io cost (initialState baselineSubmission input) ms /\
target_state_rel riscvTarget bootstrapEndpoint ms.
Proof.
destruct (bootstrap_cost io _ baseline_machine_domain (baseline_initial_relation input))
as [cost [ms [bound [shift [rel domain]]]]].
exists cost,ms; rewrite (proj2 original_bootstrap_step_count) in bound. auto.
Qed.

Import GasLimit.
Import NatE Challenge Observations SourceSemantics.
Import Qze9.

Theorem finite_of_native_budget k : Certificate baselineSubmission infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
~ timed_out baselineSubmission (sourceFfi input) k ms) ->
Certificate (with_budget baselineSubmission (23077+k)) (finite (23077+k)).
Proof.
intros baseline bounded. apply finite_of_target_budget; [exact baseline|].
intros input gas out events source covered timeout.
destruct (initial_bootstrap_price input (sourceFfi input)) as [n [ms [bound [shift rel]]]].
apply (bounded input gas out events source covered ms rel).
pose proof (timeout_downward baselineSubmission (sourceFfi input) (k+n) (23077+k) (initialState baselineSubmission input)
ltac:(lia) timeout) as T.
unfold timed_out in *. rewrite shift in T. exact T.
Qed.
End Qzf5.

Module Qzf6.
Import Base.
Import list.
Import sptree.
Import backend lab_filter lab_to_target.
Import CompilerConfig Sections.
Import BaselineCompiler.
Import Qzf4.
Import Metadata.
Open Scope N_scope.

Definition filtered_guest := lab_filter.filter_skip Sections.sections.
Definition baseline_lab_config := lab_conf baselineBackendConfig.
Definition layout_ffis := TAKE baselineFirst baselineNames.
Definition guest_layout := remove_labels (init_clock baseline_lab_config) ac 0 LN layout_ffis filtered_guest.
Definition guest_dispatch_width :=
match guest_layout with Some (layout,_) => Some (reflected_lab_width layout) | None => None end.

(** Uses the same FFI prefix and section filtering as priced_lab_entry. *)
Example guest_dispatch_width_checked : guest_dispatch_width = Some 7.
Proof. vm_cast_no_check (eq_refl (Some 7)). Qed.
Local Opaque guest_layout.
End Qzf6.

Module Qzf7.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Import Qzf3.

Import Qzf4 Qzf5 Qze9.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.


(** A simulated baseline Lab image cannot execute Install. Its machine
    configuration includes mapped writes, and the compiler invariant
    permits dynamic installation only with exclusively external FFIs. *)
Lemma baseline_lab_limits {F} p layout labs (s : labSem.state 64 config F) a ms :
state_rel (machineConfig baselineSubmission,(layout,(labs,p))) s a ms ->
@lab_limits F (labSem.code s) layout (reflected_lab_width layout).
Proof.
intro R. apply state_rel_iff in R.
assert (static : no_install layout).
{ destruct (sr_no_install_or_no_share_mem R) as [[_ only_ext]|N]; [|exact N].
exfalso. unfold is_true in only_ext. rewrite EVERY_Forall,Forall_forall in only_ext.
specialize (only_ext (SharedMem MappedWrite) ltac:(right; right; left; reflexivity)).
apply (proj1 (bool_decide_spec _)) in only_ext as [x E]; discriminate E. }
intros u C line fetched. split.
- unfold layout_price,reflected_lab_width. apply N.add_le_mono_l,N.Div0.div_le_mono.
pose proof (proj2 (layout_summary_sound layout) 0 (pc u)); lia.
- destruct line as [| |op w bs n]; try exact Logic.I.
destruct op; try exact Logic.I.
unfold asm_fetch in fetched. rewrite C in fetched.
pose proof (code_similar_IMP_asm_fetch_aux_line_similar (pc u) _ _ (sr_code_similar R)) as similar.
rewrite fetched in similar. destruct similar as [[bad _]|(x & y & E & Y & sim)]; [discriminate|].
injection E as <-. destruct y as [| |cmd w' bs' n']; cbn in sim; try contradiction.
subst cmd. exact (static _ _ _ _ Y).
Qed.

(** A Lab halt supplies the non-timeout needed by the baseline certificate.
    Simulation is preserved when the Lab clock is set to the proved bound. *)



Definition lab_submission_budget layout ticks := 23077 + reflected_lab_width layout * ticks.





(** Accept the clock chosen by the upstream compiler simulation. Only
    consumed Lab ticks enter the score. A halting instruction can observe
    the clock without decrementing it, hence the final extra dispatch. *)
Theorem finite_of_lab_consumption source layout consumed :
Certificate baselineSubmission infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
exists (s : labSem.state 64 config _) p labs a result t ticks,
labSem.code s = source /\ ffi s = sourceFfi input /\
state_rel (machineConfig baselineSubmission,(layout,(labs,p))) s a ms /\
oracle_tie (machineConfig baselineSubmission) ms s /\
labSem.evaluate (labSem.set_clock ticks s) = (Halt result,t) /\
ticks - clock t <= consumed) ->
Certificate (with_budget baselineSubmission (lab_submission_budget layout (1+consumed)))
(finite (lab_submission_budget layout (1+consumed))).
Proof.
intros baseline halts. apply finite_of_native_budget; [exact baseline|].
intros input G out events E Cov ms Rel.
destruct (halts input G out events E Cov ms Rel) as [s [p [labs [a [res [t [ticks [C [F [R [O [H spent]]]]]]]]]]]].
pose proof (baseline_lab_limits p layout labs s a ms R) as limits. rewrite C in limits.
destruct (layout_spent_bound p layout labs source _ limits (labSem.set_clock ticks s) (Halt res) t C H
ltac:(discriminate) (machineConfig baselineSubmission) a ms eq_refl
(oracle_tie_clock _ _ _ _ O) (state_rel_clock _ _ _ _ _ R)) as [cost [ms' [B run]]].
change (clock (labSem.set_clock ticks s)) with ticks in B.
assert (budget : cost <= reflected_lab_width layout*(1+consumed)).
{ eapply N.le_trans; [exact B|apply N.mul_le_mono_l]; lia. }
pose proof (targetProps.evaluate_clock_le _ _ _ _ _ _ _ _ run ltac:(discriminate) budget) as done_.
change (labSem.ffi (labSem.set_clock ticks s)) with (labSem.ffi s) in done_.
unfold timed_out; rewrite <- F,done_; discriminate.
Qed.
End Qzf7.

Module Qzf8.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.




Import Configuration.
Import LabPrice Qzef Qzf0 Qzf1 Qzf2.
Import Qzf3.

Import Qzf4 Qzf5 Qze9.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.


Import Qzf6 Qzf7.
Local Opaque guest_layout filtered_guest.

Definition scored_guest_layout := match guest_layout with Some (layout,_) => layout | None => [] end.
Lemma scored_guest_width : reflected_lab_width scored_guest_layout = 7.
Proof.
pose proof guest_dispatch_width_checked as W. unfold guest_dispatch_width in W.
unfold scored_guest_layout. destruct guest_layout as [[layout labs]|]; [injection W; auto|discriminate W].
Qed.

Definition guest_native_budget ticks := 23077 + 7*(1+ticks).
Theorem finite_of_guest_lab_consumption consumed :
Certificate baselineSubmission infinity ->
(forall input, declaredGasLimit input <= 200000000 ->
forall out events, sourceBehaviour input = Terminate out events -> coveredOutcome out ->
forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
exists (s : labSem.state 64 config _) layout labs p a result t ticks,
guest_layout = Some (layout,labs) /\ labSem.code s = filtered_guest /\
ffi s = sourceFfi input /\
state_rel (machineConfig baselineSubmission,(layout,(labs,p))) s a ms /\
oracle_tie (machineConfig baselineSubmission) ms s /\
labSem.evaluate (labSem.set_clock ticks s) = (Halt result,t) /\ ticks - clock t <= consumed) ->
Certificate (with_budget baselineSubmission (guest_native_budget consumed)) (finite (guest_native_budget consumed)).
Proof.
intros baseline runs.
replace (guest_native_budget consumed) with (lab_submission_budget scored_guest_layout (1+consumed))
by (unfold lab_submission_budget,guest_native_budget; rewrite scored_guest_width; reflexivity).
apply (finite_of_lab_consumption filtered_guest scored_guest_layout consumed baseline).
intros input gas out events source cov ms R.
destruct (runs input gas out events source cov ms R) as
(s & layout & labs & p & a & result & t & ticks & E & cod & F & rel & oracle & halt & spent).
exists s,p,labs,a,result,t,ticks. unfold scored_guest_layout. rewrite E. exact (conj cod (conj F (conj rel (conj oracle (conj halt spent))))).
Qed.
End Qzf8.

Module Qzf9.
Import Base.
Import arithmetic.
Import Qzf8 Qz22.
Open Scope N_scope.

Definition lab_budget_from_attempt attempt :=
7313*(114948*SUC(source_overhead+attempt)+1)+7312.

Definition native_budget_from_attempt attempt :=
guest_native_budget (lab_budget_from_attempt attempt).



(** Strict comparison against the checked-out evm.fast submission/claim.json. *)
End Qzf9.

Module Qzfa.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Definition block_index (w:word 64) := (heapEnd / 64 + 1) - ((N.max sourceBase (w2n w)) / 64).
Definition block_limit := heapEnd / 64 + 1 - sourceBase / 64.
Lemma block_index_bounded w : block_index w<=block_limit.
Proof.
unfold block_index,block_limit;apply N.sub_le_mono_l,N.div_le_mono;[discriminate|apply N.le_max_l].
Qed.
Lemma next_block_index w : writable_base w -> block_index (w+n2w 64)%w < block_index w.
Proof.
intros [low high];unfold block_index,word_add;rewrite w2n_n2w;change (w2n (n2w 64:word 64)) with 64.
rewrite N.mod_small by (change (dimword 64) with 18446744073709551616;change heapEnd with 33806089704 in high;lia).
rewrite !N.max_r by lia.
replace (w2n w+64) with (w2n w+1*64) by lia;rewrite N.div_add by discriminate.
assert (w2n w/64<=heapEnd/64) by (apply N.div_le_mono;lia).
lia.
Qed.
Definition scan_blocks {F} (s:state 64 F) :=
match eval s hash_ptr with Some(Val(Word w))=>block_index w | _=>0 end.
Definition block_step f stp := Seq (discard f [stp;hash_ptr]) (Assign Local (strlit "i") (increment (strlit "i") (n2w 64))).
Lemma scan_block_progress {F} f stp (s t:state 64 F) :
(forall (s u:state 64 F) w,mapped s -> eval s hash_ptr=Some(ValWord w) -> evaluate(discard f [stp;hash_ptr],s)=(None,u) -> writable_base w) -> mapped s -> evaluate((block_step f stp),s)=(None,t) ->
scan_blocks t<scan_blocks s.
Proof.
intros reads M E;pose proof E as Run;unfold block_step in E;destruct (seq_done _ _ _ _ E) as (u & C & S).
destruct (discard_done _ _ _ _ C) as [_ [vs args]];cbn [extra.OPT_MMAP] in args.
destruct (eval s stp),(eval s hash_ptr) as [actual|] eqn:ptr;try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (reads s u _ M A C) as Valid.
pose proof (counter_effect_sound (strlit "p") (block_step f stp) 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") (block_step f stp) 64 eq_refl s idx I) as Inc.
rewrite Run,(proj1 WORD_ADD_0) in K;rewrite Run in Inc.
unfold scan_blocks,hash_ptr;rewrite A,(indexed_pointer _ _ _ _ K Inc),WORD_ADD_ASSOC.
exact (next_block_index _ Valid).
Qed.

Definition sha_loop_extra callee (g:exp 64) (body:prog 64) :=
option_map (fun price=>(statement_steps (While g body)+price)*(1+block_limit)) (normal_quote callee body).
Lemma block_loop_fine {F} f stp g price :
(forall (s u:state 64 F) w,mapped s -> eval s hash_ptr=Some(ValWord w) -> evaluate(discard f [stp;hash_ptr],s)=(None,u) -> writable_base w) -> @fine_budget F statement_steps (block_step f stp) price ->
@fine_budget F statement_steps (While g (block_step f stp)) (statement_steps (While g (block_step f stp))+(statement_steps (While g (block_step f stp))+price)*(1+block_limit)).
Proof.
intros reads body s r t k M E good W.
set (loop:=While g (block_step f stp)).
eapply N.le_trans with (m:=statement_steps loop+(statement_steps loop+price)*(1+scan_blocks s)).
- eapply (ranked_fine_work statement_steps g (block_step f stp) (fun st n=>mapped st /\ n=1+scan_blocks st) price);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st n v res u [Map ->] _ _ _ Run ok;split.
+ intros j J;exact (body (dec_clock st) res u j Map Run ok J).
+ destruct res as [exit|];[destruct exit|];try lia.
* exfalso;exact (no_continue (block_step f stp) eq_refl _ _ Run).
* exists (1+scan_blocks u);split;[|split;[exact (mapped_preserved _ _ _ _ Run Map)|reflexivity]].
pose proof (scan_block_progress f stp (dec_clock st) u reads Map Run) as lt;change (scan_blocks (dec_clock st)) with (scan_blocks st) in lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold scan_blocks;destruct (eval s hash_ptr) as [[[w]| | ]|];try apply N.le_0_l;apply block_index_bounded.
Qed.

Lemma checked_sha_loop {F} callee : @normal_env F callee -> @loop_obligations (sha_loop_extra callee) F sha_body.
Proof.
intros env;cbn [sha_body function_body guestFn_sha256 body loop_obligations];repeat split.
intros n Q;unfold sha_loop_extra in Q;change (option_map (fun price=>(statement_steps (While (Cmp NotLower (Var Local (strlit "len")) (Op Add [Var Local (strlit "i");panLang.Const(n2w 64)])) sha_step)+price)*(1+block_limit)) (normal_quote callee sha_step)=Some n) in Q.
destruct (normal_quote callee sha_step) as [b|] eqn:B;[|discriminate Q];injection Q as <-.
exact (block_loop_fine "sha256_block" (Var Global (strlit "sha_st")) (Cmp NotLower (Var Local (strlit "len")) (Op Add [Var Local (strlit "i");panLang.Const(n2w 64)])) b (fun s u w=>sha_call_reads s u _ _ w) (normal_quote_sound _ env _ _ B)).
Qed.
Definition sha_fine_quote callee := normal_quote_using (sha_loop_extra callee) callee sha_body.
Lemma sha_fine_sound {F} callee n : @normal_env F callee -> sha_fine_quote callee=Some n ->
@fine_budget F statement_steps sha_body n.
Proof. intros env;apply normal_quote_using_sound;[exact env|exact (checked_sha_loop _ env)]. Qed.

Definition sha_work := 470391984224908195826.


Local Opaque crypto_caller_prices sha_fine_quote.
End Qzfa.

Module Qzfb.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz8c Qzd5 Qzbe.
Definition rmd_block := function_body guestFn_ripemd160_block.
Definition rmd_address := Op Add [Var Local (strlit "blk");Panop Mul [Var Local (strlit "i");panLang.Const(n2w 4)]] : exp 64.
Lemma rmd_block_reads {F} (s t:state 64 F) w v : memaddrs s=ordinaryDomain -> has_word s (strlit "blk") w ->
evaluate(rmd_block,s)=(Some(panSem.Return v),t) -> writable_base w.
Proof.
intros D W E;destruct (Classical_Prop.classic (writable_base w)) as [valid|bad];[exact valid|exfalso].
destruct (returned_decl _ _ _ _ _ _ _ E) as (idx & u & [= <-] & Run & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (addr:eval entry rmd_address=Some(ValWord w)).
{ unfold entry,rmd_address;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE,W.
change (Some(ValWord(w+n2w 0)%w)=Some(ValWord w));rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof (out_of_range_load true entry rmd_address w D addr bad) as No.
change (eval entry (LoadByte rmd_address)=None) in No.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
match type of Run with context [evaluate(While ?g ?p,?st)] =>set (guard:=g) in *;set (body:=p) in * end.
rewrite (evaluate_eqn (While guard body)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (G:eval entry guard=Some(ValWord(n2w 1))) by (unfold entry,guard;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Run;change (negb (bool_decide (n2w 1=n2w 0:>word 64))) with true in Run.
destruct (clock entry=?0);[discriminate Run|].
match type of Run with context [evaluate(body,?st)]=>set (z:=st) in * end.
unfold body at 1 in Run;rewrite (evaluate_eqn (Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Store _ _)) in Run;cbn [evaluate_body] in Run.
match type of Run with context [eval z (Op Or ?xs)] =>
assert (Fail:eval z (Op Or xs)=None) by (eapply failed_operand;[left;reflexivity|exact No]);
rewrite Fail in Run end.
repeat match type of Run with context [match eval z ?e with _=>_ end]=>destruct (eval z e) as [[[x]| | ]|] end;discriminate Run.
Qed.

Import Qzfa Qz33 Qz8e.
Definition rmd_block_entry : FLOOKUP guest_table (strlit "ripemd160_block")=
Some ([(strlit "hp",One);(strlit "blk",One)],(rmd_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rmd_call_reads {F} (s t:state 64 F) stp addr w : mapped s -> eval s addr=Some(ValWord w) ->
evaluate(discard "ripemd160_block" [stp;addr],s)=(None,t) -> writable_base w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite V in E;destruct (eval s stp);try discriminate E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite (proj1 M),rmd_block_entry in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(rmd_block,?entry)] =>
destruct (evaluate(rmd_block,entry)) as [[exit|] u] eqn:B;[destruct exit|];try discriminate E;
exact (rmd_block_reads entry u w _ (proj2 M) eq_refl B) end.
Qed.
Definition rmd_extra callee (g:exp 64) (p:prog 64) := match g with
| Cmp NotLower _ _=>sha_loop_extra callee g p
| _=>match normal_quote callee p with Some b=>iteration_price statement_steps g p b|None=>None end end.


Definition rmd_body := function_body guestFn_ripemd160.


Definition rmd_quote callee := normal_quote_using (rmd_extra callee) callee rmd_body.







Local Opaque rmd_quote crypto_caller_prices.
End Qzfb.

Module Qzfc.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz31 Qz6 Qz33 Qz8e Qz7b Qz17 Qz7d Qz10 Qzc Qz7c.
Open Scope N_scope.

Import Qzbc Qzd5 Qzd4 Qzd6 Qzce.
Import finite_map.
Import mlstring.
Import string.
Lemma unit_work_from {F} project key guard body limit price
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@fine_budget F statement_steps body price) :
let p:=While guard body in forall (s:state 64 F) r t k, mapped s ->evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=statement_steps p+(statement_steps p+price)*(limit-ordered_index project s key).
Proof.
intros p s r t k M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).

eapply (ranked_fine_work statement_steps guard body (fun st j=>mapped st /\ j=rank st) price);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz fuel run ok;split.
- intros h H;exact (cost (dec_clock st) res u h Map run ok H).
- destruct (taken _ _ G nz) as (w & word & lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.

Definition signed_guard key bound := Cmp Less (Var Local key) (panLang.Const bound) : exp 64.
Lemma signed_region_work {F} key sh init bound b q price last :
nested_stride key b=Some 1 -> @fine_budget F statement_steps b price -> @fine_budget F statement_steps q last ->
let g:=signed_guard key bound in @fine_budget F statement_steps (Dec key sh (panLang.Const init) (Seq (While g b) q))
(2+(1+((4+(4+price)*(signed_index bound-signed_index init))+last))).
Proof.
intros stride paid tail g s r t k M E ok W.
refine (fine_decl_at _ _ _ _ _ _ _ _ (1+((4+(4+price)*(signed_index bound-signed_index init))+last)) _ E ok W).
intros v [= <-] u o h;set (entry:=set_var key (ValWord init) s).
apply (sequence_work_at _ q (4+(4+price)*(signed_index bound-signed_index init)) last entry M);[|exact tail].
assert (V:has_word entry key init) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
intros result final j R nt J.
assert (safe:signed_index bound<dimword 64) by (unfold signed_index;apply N.mod_lt;discriminate).
pose proof (unit_work_from signed_index key g b (signed_index bound) price
(fun w lt=>signed_index_step w 1 (signed_index bound) lt ltac:(lia))
(fun st v G NZ=>signed_guard_taken st key (panLang.Const bound) v G NZ) stride paid entry result final j M R nt J) as Cost.
rewrite (ordered_index_word _ _ _ _ V) in Cost;exact Cost.
Qed.
Inductive literal_plan : prog 64 -> Type :=
| Priced p : literal_plan p
| BindLocal key sh e q : literal_plan q -> literal_plan (Dec key sh e q)
| CountSigned key sh init bound b q : literal_plan q ->
literal_plan (Dec key sh (panLang.Const init) (Seq (While (signed_guard key bound) b) q)).
Fixpoint literal_price callee p (plan:literal_plan p) : option N :=
match plan with
| Priced q=>normal_quote callee q
| BindLocal _ _ e q tail=>prefix_grade (1+operand_steps e) (literal_price callee q tail)
| CountSigned key _ init bound b q tail=>match nested_stride key b with
|Some 1=>match normal_quote callee b,literal_price callee q tail with Some n,Some m=>
Some (2+(1+((4+(4+n)*(signed_index bound-signed_index init))+m)))|_,_=>None end|_=>None end
end.
Local Opaque signed_index normal_quote nested_stride.
Lemma literal_price_sound {F} callee : @normal_env F callee -> forall p (plan:literal_plan p) n,
literal_price callee p plan=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env p plan;induction plan as [p|key sh e q tail IH|key sh init bound b q tail IH];cbn [literal_price];intros n Q.
- exact (normal_quote_sound _ env p n Q).
- destruct (literal_price callee q tail) as [m|] eqn:S;[|discriminate Q];injection Q as <-.
intros s r t k M E good W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E good W).
intros v V u o h;exact (IH m eq_refl (set_var key v s) o u h M).
- destruct (nested_stride key b) as [[|[x|x|]]|] eqn:step;try discriminate Q.
destruct (normal_quote callee b) as [a|] eqn:B,(literal_price callee q tail) as [m|];try discriminate Q.
assert (eq:n=2+(1+((4+(4+a)*(signed_index bound-signed_index init))+m))) by congruence;subst n.
exact (signed_region_work _ sh _ _ _ q a m step (normal_quote_sound _ env _ _ B) (IH _ eq_refl)).
Qed.

Ltac plan_literal_loops :=
lazymatch goal with
| |- literal_plan (Dec ?key ?sh (panLang.Const ?init) (Seq (While (Cmp Less (Var Local ?key) (panLang.Const ?bound)) ?b) ?q)) =>
refine (CountSigned key sh init bound b q _);plan_literal_loops
| |- literal_plan (Dec ?key ?sh ?e ?q) =>refine (BindLocal key sh e q _);plan_literal_loops
| |- literal_plan ?q=>exact (Priced q) end.
Import Qzfb.
Import Ast.
Definition rmd_plan : literal_plan rmd_block.
Proof. unfold rmd_block;cbn [Qz3.function_body guestFn_ripemd160_block body];plan_literal_loops. Defined.

Definition finish_body := Qz3.function_body guestFn_sha256_finish.
Definition finish_plan : literal_plan finish_body.
Proof. unfold finish_body;cbn [Qz3.function_body guestFn_sha256_finish body];plan_literal_loops. Defined.
Definition hash_inner_prices table := let c:=normal_lookup table in
(literal_price c rmd_block rmd_plan,literal_price c finish_body finish_plan).

Example checked_inner_prices : hash_inner_prices crypto_caller_prices=(Some 32589,Some 417).
Proof. vm_compute;reflexivity. Qed.
Local Opaque literal_price crypto_caller_prices.
Definition hash_inner_table := crypto_caller_prices |+ (strlit "ripemd160_block",32589) |+ (strlit "sha256_finish",417).
Lemma hash_inner_sound {F} : @normal_env F (normal_lookup hash_inner_table).
Proof.
unfold hash_inner_table;apply (put_body_bound _ _ [(strlit "stp",One);(strlit "out",One)] finish_body One _).
- apply (put_body_bound _ _ [(strlit "hp",One);(strlit "blk",One)] rmd_block One _).
+ exact crypto_callers_sound.
+ vm_compute;reflexivity.
+ exact (literal_price_sound _ crypto_callers_sound _ rmd_plan _ (f_equal fst checked_inner_prices)).
- vm_compute;reflexivity.
- exact (literal_price_sound _ crypto_callers_sound _ finish_plan _ (f_equal snd checked_inner_prices)).
Qed.
End Qzfc.

Module Qzfd.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz31 Qz6 Qz33 Qz8e Qz7b Qz17 Qz7d Qz10 Qzc Qz7c.
Open Scope N_scope.

Import Qzbc Qzd5 Qzd4 Qzd6 Qzce.
Import finite_map.
Import mlstring.
Import string.
Import Qzfc Qzfa Qzfb Qz8d.


Import Qz8c Qzd2 Qz11 Qz1 Qz60 Qzd4.
Import Ast.
Lemma reset_loop_work {F} key init bound b q price last :
nested_stride key b=Some 1 -> @fine_budget F statement_steps b price -> @fine_budget F statement_steps q last ->
let g:=signed_guard key bound in @fine_budget F statement_steps (Seq (Assign Local key (panLang.Const init)) (Seq (While g b) q))
(1+(2+(1+((4+(4+price)*(signed_index bound-signed_index init))+last)))).
Proof.
intros stride paid tail g s r t k M E ok W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
set (a:=Assign Local key (panLang.Const init):prog 64) in *.
destruct (evaluate(a,s)) as [[exit|] u] eqn:Run.
- injection W as <-;change (1+2<=1+(2+(1+((4+(4+price)*(signed_index bound-signed_index init))+last))));apply N.add_le_mono_l,N.le_add_r.
- unfold a in Run;destruct (assignment_state _ _ _ _ Run) as (v & [= <-] & ->).
set (entry:=set_var key (ValWord init) s) in *.
set (loop:=While g b) in *.
destruct (source_work_total statement_steps (Seq loop q) entry) as [j Original];pose proof Original as J.
unfold loop in J at 1;rewrite source_work_unfold in J;cbn [work_layer] in J;fold loop in J;rewrite J in W.
change (Some(1+(2+j))=Some k) in W;assert (total:k=1+(2+j)) by congruence;rewrite total.
apply N.add_le_mono_l,N.add_le_mono_l.
eapply (sequence_work_at loop q (4+(4+price)*(signed_index bound-signed_index init)) last entry M);[|exact tail|exact E|exact ok|exact Original].
assert (local:has_word entry key init) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
intros res final h R nt H;pose proof (unit_work_from signed_index key g b (signed_index bound) price
(fun w lt=>signed_index_step w 1 (signed_index bound) lt ltac:(unfold signed_index;pose proof (N.mod_lt (w2n bound+INT_MIN 64) (dimword 64) ltac:(discriminate));lia))
(fun st v G NZ=>signed_guard_taken st key (panLang.Const bound) v G NZ) stride paid entry res final h M R nt H) as Cost.
rewrite (ordered_index_word _ _ _ _ local) in Cost;exact Cost.
Qed.

Import Qzb Qz3 Qz5 Qz26 Qz19 Qz7.
Section HashPlan.
Variable f : string.
Variable stp : exp 64.
Inductive hash_plan : prog 64 -> Type :=
| Ordinary p : hash_plan p
| Scan64 g : hash_plan (While g (block_step f stp))
| Concat p q : hash_plan p -> hash_plan q -> hash_plan (Seq p q)
| BindValue key sh e q : hash_plan q -> hash_plan (Dec key sh e q)
| BindResult key sh name args q : hash_plan q -> hash_plan (DecCall key sh name args q)
| ResetCount key init bound b q : hash_plan q ->
hash_plan (Seq (Assign Local key (panLang.Const init)) (Seq (While (signed_guard key bound) b) q)).
Fixpoint hash_price c p (plan:hash_plan p) : option N :=
match plan with
| Ordinary q=>normal_quote c q
| Scan64 g=>let body:=block_step f stp in let d:=statement_steps (While g body) in
option_map (fun b=>d+(d+b)*(1+block_limit)) (normal_quote c body)
| Concat x y leftp rightp=>prefix_grade 1 (sum_grades (hash_price c x leftp) (hash_price c y rightp))
| BindValue _ _ e q tail=>prefix_grade (1+operand_steps e) (hash_price c q tail)
| BindResult key sh name args q tail=>prefix_grade (statement_steps (DecCall key sh name args q)) (sum_grades (c name) (hash_price c q tail))
| ResetCount key init bound b q tail=>match nested_stride key b with Some 1=>
match normal_quote c b,hash_price c q tail with Some n,Some m=>Some (1+(2+(1+((4+(4+n)*(signed_index bound-signed_index init))+m))))|_,_=>None end|_=>None end
end.
Local Opaque normal_quote block_limit statement_steps signed_index.
Lemma hash_price_sound {F} c : @normal_env F c ->
(forall (s u:state 64 F) w,mapped s -> eval s hash_ptr=Some(ValWord w) -> evaluate(discard f [stp;hash_ptr],s)=(None,u) -> writable_base w) ->
forall p (plan:hash_plan p) n,hash_price c p plan=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env reads p plan;induction plan as [p|g|p q l IHl rr IHr|key sh e q tail IH|key sh name args q tail IH|key init bound b q tail IH];cbn [hash_price];intros n Q.
- exact (normal_quote_sound _ env _ _ Q).
- destruct (normal_quote c (block_step f stp)) as [b|] eqn:B;[|discriminate].
injection Q as <-;exact (block_loop_fine f stp g b reads (normal_quote_sound _ env _ _ B)).
- destruct (hash_price c p l) as [a|],(hash_price c q rr) as [b|];try discriminate Q.
change (Some(1+(a+b))=Some n) in Q;assert (eq:n=1+(a+b)) by congruence;subst n.
intros s r t k M;exact (sequence_work_at p q a b s M (fun o u j=>IHl _ eq_refl s o u j M) (IHr _ eq_refl) r t k).
- destruct (hash_price c q tail) as [m|];[|discriminate Q];injection Q as <-.
intros s r t k M E ok W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V u o h;exact (IH m eq_refl (set_var key v s) o u h M).
- destruct (c name) as [a|] eqn:A,(hash_price c q tail) as [b|];try discriminate Q.
injection Q as <-;intros s r t k M;refine (declaration_call_work_at key sh name args q a b s (fun _=>True) M _ _ r t k).
+ intros ps pc rt ls L;split;[|auto];intros o u j;exact (env _ _ _ _ _ L A (set_locals ls (dec_clock s)) o u j M).
+ intros u ls Mu _ o z j;exact (IH _ eq_refl (set_locals ls u) o z j Mu).
- destruct (nested_stride key b) as [[|[x|x|]]|] eqn:step;try discriminate Q.
destruct (normal_quote c b) as [a|] eqn:B,(hash_price c q tail) as [m|];try discriminate Q.
assert (eq:n=1+(2+(1+((4+(4+a)*(signed_index bound-signed_index init))+m)))) by congruence;subst n.
exact (reset_loop_work key init bound b q a m step (normal_quote_sound _ env _ _ B) (IH m eq_refl)).
Qed.
End HashPlan.

Ltac plan_hash :=
lazymatch goal with
| |- hash_plan ?f ?stp (Seq (Assign Local ?key (panLang.Const ?init)) (Seq (While (Cmp Less (Var Local ?key) (panLang.Const ?bound)) ?b) ?q)) =>
refine (ResetCount f stp key init bound b q _);plan_hash
| |- hash_plan ?f ?stp (While ?g _) =>exact (Scan64 f stp g)
| |- hash_plan ?f ?stp (Seq ?p ?q)=>refine (Concat f stp p q _ _);plan_hash
| |- hash_plan ?f ?stp (Dec ?key ?sh ?e ?q)=>refine (BindValue f stp key sh e q _);plan_hash
| |- hash_plan ?f ?stp (DecCall ?key ?sh ?name ?args ?q)=>refine (BindResult f stp key sh name args q _);plan_hash
| |- hash_plan ?f ?stp ?p=>exact (Ordinary f stp p) end.
Definition rmd_program_plan : hash_plan "ripemd160_block" (Var Global (strlit "rmd_h")) rmd_body.
Proof. unfold rmd_body;cbn [function_body guestFn_ripemd160 body];plan_hash. Defined.
Definition rmd_program_quote c:=hash_price _ _ c _ rmd_program_plan.

Definition hash_body_costs table := let c:=normal_lookup table in (sha_fine_quote c,rmd_program_quote c).
Example checked_hash_bodies : hash_body_costs hash_inner_table=(Some 10345314629618,Some 22262887733277).
Proof. vm_compute;reflexivity. Qed.
Local Opaque sha_fine_quote hash_price hash_inner_table.
Definition hash_seed := hash_inner_table |+ (strlit "sha256",10345314629618) |+ (strlit "ripemd160",22262887733277).
Lemma hash_seed_sound {F} : @normal_env F (normal_lookup hash_seed).
Proof.
set (args:=[(strlit "p",One);(strlit "n",One);(strlit "out",One)]).
unfold hash_seed;apply (put_body_bound _ _ args rmd_body One _).
- apply (put_body_bound _ _ [(strlit "p",One);(strlit "len",One);(strlit "out",One)] sha_body One _).
+ exact hash_inner_sound.
+ vm_compute;reflexivity.
+ exact (@sha_fine_sound F _ _ hash_inner_sound (f_equal fst checked_hash_bodies)).
- vm_compute;reflexivity.
- exact (@hash_price_sound "ripemd160_block" (Var Global (strlit "rmd_h")) F (normal_lookup hash_inner_table) hash_inner_sound (fun s u w=>rmd_call_reads s u (Var Global (strlit "rmd_h")) hash_ptr w) _ rmd_program_plan _ (f_equal snd checked_hash_bodies)).
Qed.
Import Qzcf Qz72.
Definition hash_precompiles := List.map strlit ["pre_sha256";"pre_ripemd160"].
Definition hash_precompile_table := List.fold_left add_with_ticks hash_precompiles hash_seed.
Lemma hash_precompile_sound {F} : @normal_env F (normal_lookup hash_precompile_table).
Proof.
exact (Qz72.fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F) hash_precompiles hash_seed hash_seed_sound).
Qed.
End Qzfd.

Module Qzfe.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qzfd Qzd7 Qzfa Qzfc.
Import Qzd2 Qzd4 Qzbc Qz11 Qzd3.
Lemma seq_after_work {F} (s:state 64 F) p q a b :
Qzd2.work_at s p a -> (forall u,evaluate(p,s)=(None,u) -> Qzd2.work_at u q b) ->
Qzd2.work_at s (Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left _ _ _ L ltac:(discriminate) J);pose proof (right u eq_refl _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.
Definition sha_init := match sha_body with Seq p _=>p|_=>panLang.Skip end.
Definition sha_padding := match sha_body with Seq _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.










Local Opaque hash_inner_table normal_lookup normal_quote sha_init sha_padding.
End Qzfe.

Module Qzff.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzdd Qzde.
Open Scope N_scope.

Import lemmas.
Import asm.
Definition cmp_bit (b:bool):word 64 := if b then n2w 1 else n2w 0.
Definition bit_return (b:bool) : prog 64 :=panLang.Return (panLang.Const(cmp_bit b)).
Definition low_body (a b:exp 64) := Seq (If (Cmp Lower a b) (bit_return true) panLang.Skip) (bit_return false).
Definition high_body (a b:exp 64) rest :=Seq (If (Cmp NotEqual a b) (low_body a b) panLang.Skip) rest.
Local Opaque evaluate.
Lemma low_result {F} (s:state 64 F) a b x y :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(low_body a b,s)=(Some(panSem.Return(ValWord(cmp_bit (w2n x<?w2n y)))),empty_locals s).
Proof.
intros A B;unfold low_body;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n;destruct (w2n x<?w2n y);
cbn [bool_decide negb];unfold bit_return;rewrite ?(evaluate_eqn panLang.Skip),!(evaluate_eqn (panLang.Return _));reflexivity.
Qed.
Lemma high_result {F} (s:state 64 F) a b rest x y :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(high_body a b rest,s)=if decide(x=y) then evaluate(rest,s)
else (Some(panSem.Return(ValWord(cmp_bit(w2n x<?w2n y)))),empty_locals s).
Proof.
intros A B;unfold high_body;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite A,B.
cbn [word_cmp ValWord];unfold bool_decide;destruct (decide(x=y));
cbn [bool_decide negb];[rewrite (evaluate_eqn panLang.Skip)|rewrite (low_result _ _ _ _ _ A B)];reflexivity.
Qed.
Definition compare_high (x y:word 64) (low:bool) := if decide(x=y) then low else w2n x<?w2n y.
Lemma compare_row {F} (s:state 64 F) a b rest x y low :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(rest,s)=(Some(panSem.Return(ValWord(cmp_bit low))),empty_locals s) ->
evaluate(high_body a b rest,s)=(Some(panSem.Return(ValWord(cmp_bit(compare_high x y low)))),empty_locals s).
Proof. intros A B R;rewrite (high_result _ _ _ _ _ _ A B);unfold compare_high;destruct (decide _);assumption || reflexivity. Qed.
Lemma value_snoc xs x : limbs_value (xs++[x])=limbs_value xs+limb_modulus xs*w2n x.
Proof.
induction xs;cbn [List.app limbs_value limb_modulus];[lia|rewrite IHxs;unfold radix;ring].
Qed.
Lemma modulus_length xs ys : List.length xs=List.length ys -> limb_modulus xs=limb_modulus ys.
Proof. revert ys;induction xs;intros [|y ys] L;try discriminate;[reflexivity|cbn [limb_modulus];rewrite (IHxs ys);congruence || now injection L]. Qed.
Lemma snoc_order xs ys x y : List.length xs=List.length ys ->
(limbs_value(xs++[x])<?limbs_value(ys++[y]))=
compare_high x y (limbs_value xs<?limbs_value ys).
Proof.
intro len;rewrite !value_snoc,<- (modulus_length _ _ len).
pose proof (limbs_below_modulus xs) as X;pose proof (limbs_below_modulus ys) as Y.
rewrite <- (modulus_length _ _ len) in Y;unfold compare_high.
destruct (decide(x=y)) as [->|D];[apply Bool.eq_true_iff_eq;rewrite !N.ltb_lt;lia|].
assert (w2n x<>w2n y) by (intro Eq;apply D,word_eq_w2n,Eq).
apply Bool.eq_true_iff_eq;rewrite !N.ltb_lt.
set (m:=limb_modulus xs) in *.
destruct (N.lt_ge_cases (w2n x) (w2n y)).
- assert (Hle:w2n x+1<=w2n y) by lia;pose proof (N.mul_le_mono_l _ _ m Hle);nia.
- assert (Hle:w2n y+1<=w2n x) by lia;pose proof (N.mul_le_mono_l _ _ m Hle);nia.
Qed.

Lemma singleton_order (x y:word 64) :
(limbs_value [x]<?limbs_value [y])=(w2n x<?w2n y).
Proof. cbn [limbs_value];rewrite !N.add_0_r;reflexivity. Qed.
Ltac read_compare_field A B := cbn [eval];rewrite ?A,?B;reflexivity.

Theorem u256_lt_value {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3])) ->
evaluate(function_body guestFn_u256_lt,s)=
(Some(panSem.Return(ValWord(cmp_bit(limbs_value [a0;a1;a2;a3]<?limbs_value [b0;b1;b2;b3])))),empty_locals s).
Proof.
intros A B;cbn [function_body guestFn_u256_lt body].
pose proof (snoc_order [a0;a1;a2] [b0;b1;b2] a3 b3 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1] [b0;b1] a2 b2 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0] [b0] a1 b1 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
rewrite singleton_order;apply low_result;read_compare_field A B.
Qed.

Theorem bls_fp_lt_raw_value {F} (s:state 64 F) a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3;a4;a5])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3;b4;b5])) ->
evaluate(function_body guestFn_bls_fp_lt_raw,s)=
(Some(panSem.Return(ValWord(cmp_bit(limbs_value [a0;a1;a2;a3;a4;a5]<?limbs_value [b0;b1;b2;b3;b4;b5])))),empty_locals s).
Proof.
intros A B;cbn [function_body guestFn_bls_fp_lt_raw body].
pose proof (snoc_order [a0;a1;a2;a3;a4] [b0;b1;b2;b3;b4] a5 b5 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1;a2;a3] [b0;b1;b2;b3] a4 b4 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1;a2] [b0;b1;b2] a3 b3 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1] [b0;b1] a2 b2 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0] [b0] a1 b1 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
rewrite singleton_order;apply low_result;read_compare_field A B.
Qed.
End Qzff.
