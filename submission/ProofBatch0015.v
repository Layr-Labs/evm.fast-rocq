From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0008 ProofBatch0014 ProofBatch0003 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0010 ProofBatch0001 ProofBatch0002 ProofBatch0011 ProofBatch0012 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.backend Require backend_common.
From InitE.Guest Require Ast ByteCodec HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From InitE.Baseline Require BitmapImageFacts SourceMemoryInstallation.

Module Qz1e0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qz100 Qzda.
Local Opaque evaluate.
Import lemmas.
Import Qz109 Qz101 Qz10a Qz100 Qz10b Qzdd Qzdb Qz1.
Import SourceSemantics.
Import Qz5.
Local Opaque guest_table.
Import Qz1df.
Import asm.
Definition ltp:=strlit "ltp".
Definition sub_tail:prog 64:=Seq (panLang.Call (Some(Some(Local,r_key),None)) (strlit "u256_sub") prime_args)
(Assign Local c_key (Op Sub [Var Local c_key;Var Local ltp])).
Definition sub_correction:=DecCall ltp One (strlit "u256_lt") prime_args sub_tail.
Lemma sub_iteration {F} (s t:state 64 F) a b c d w :
code s=guest_table -> holds_limbs s r_key [a;b;c;d] -> has_word s c_key w -> 0<w2n w ->
evaluate(sub_correction,s)=(None,t) ->
exists i j k l w',holds_limbs t r_key [i;j;k;l] /\ has_word t c_key w' /\
2*w2n w'+sub_phase p256_modulus (limbs_value [i;j;k;l]) <
2*w2n w+sub_phase p256_modulus (limbs_value [a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
assert (D:FLOOKUP guest_table (strlit "u256_lt")=Some(quad_params,(function_body guestFn_u256_lt,One))) by (vm_compute;reflexivity).
destruct (prime_call_entry _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L) as (-> & X & Y).
rewrite (u256_lt_value _ _ _ _ _ _ _ _ _ X Y) in Run;injection Run as <- <-.
set (flag:=cmp_bit(limbs_value [a;b;c;d]<?p256_modulus)).
change (evaluate(sub_tail,set_var ltp (ValWord flag) (set_locals (locals s) (empty_locals (set_locals ls (dec_clock s)))) )=(None,v)) in Tail.
set (entry:=set_var ltp (ValWord flag) (set_locals (locals s) (empty_locals (set_locals ls (dec_clock s))))) in *.
unfold sub_tail in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct (evaluate(panLang.Call _ _ _,entry)) as [[z|] mid] eqn:Sub;[discriminate Tail|].
destruct (updated_local _ _ _ _ _ Sub) as (args' & p' & ls' & sh' & res & last & A' & L' & Body & Loc).
assert (R':holds_limbs entry r_key [a;b;c;d]) by (unfold entry,holds_limbs;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert (Ds:FLOOKUP guest_table (strlit "u256_sub")=Some(quad_params,(function_body guestFn_u256_sub,quad_shape))) by (vm_compute;reflexivity).
destruct (prime_call_entry entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L') as (-> & X' & Y').
destruct (p256_sub_rank _ _ _ _ _ _ _ _ X' Y' Body NZ) as (rs & Out & Lower).
destruct (sub_returns_quad _ _ _ Body) as (i & j & k & l & ->).
assert (rs=[i;j;k;l]) as -> by (apply unpack_quad;symmetry;exact Out).
assert (W:has_word mid c_key w) by (unfold has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert (B:has_word mid ltp flag) by (unfold has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval extra.OPT_MMAP] in Tail;unfold has_word in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as <-;exists i,j,k,l,(w-flag)%w;split.
- unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert (Bnd:w2n flag<=w2n w) by (unfold flag,cmp_bit;destruct (_ <? _);change (1<=w2n w) || change (0<=w2n w);lia).
rewrite word_sub_w2n by (apply WORD_LS;exact Bnd).
unfold flag,cmp_bit;destruct (limbs_value [a;b;c;d]<?p256_modulus) eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
Qed.
End Qz1e0.

Module Qz1e1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qz100 Qzda.
Local Opaque evaluate.
Import lemmas.
Import Qz109 Qz101 Qz10a Qz100 Qz10b Qzdd Qzdb Qz1.
Import SourceSemantics.
Import Qz5.
Local Opaque guest_table.
Import Qz1df.
Import asm.
Import Qz1e0.
Lemma five_return {F} (s t:state 64 F) w :
evaluate(function_body guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->
exists a b c d k,w=packed [a;b;c;d;k].
Proof.
intro E;pose proof (row_result_sound (function_body guestFn_u256_add_carry) eq_refl s t w E) as Q.
cbn [function_body guestFn_u256_add_carry body] in Q;fold zero_pair in Q.
do 4 (let lo:=fresh "lo" in let hi:=fresh "hi" in apply returned_row in Q;destruct Q as (lo & hi & Q)).
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,holds_limbs s r_key [a;b;c;d] /\ has_word s c_key w.
Lemma add_ready {F} (s t:state 64 F) w : code s=guest_table -> has_word s c_key w ->
evaluate(add_correction,s)=(None,t) -> ready t.
Proof.
intros Code C E;destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
unfold lookup_code in L;rewrite Code,add_carry_decl in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct (five_return _ _ _ Run) as (i & j & k & l & carry & ->).
set (entry:=set_var sa (packed [i;j;k;l;carry]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry sa [i;j;k;l;carry]) by (unfold entry,holds_limbs;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (W:has_word entry c_key w) by (unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct (add_tail_effect entry v w _ _ _ _ _ V W Tail) as [R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold holds_limbs|unfold has_word];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma sub_ready {F} (s t:state 64 F) w : code s=guest_table -> has_word s c_key w ->
evaluate(sub_correction,s)=(None,t) -> ready t.
Proof.
intros Code C E;destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
set (entry:=set_var ltp ret (set_locals (locals s) u)) in *.
unfold sub_tail in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct (evaluate(panLang.Call _ _ _,entry)) as [[z|] mid] eqn:Sub;[discriminate Tail|].
assert (Cm:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code).
destruct (quad_assigned _ _ _ _ _ sub_quad Cm Sub) as (i & j & k & l & R).
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval extra.OPT_MMAP] in Tail.
destruct (FLOOKUP (locals mid) c_key) as [[[cw]| | ]|];try discriminate Tail;
destruct (FLOOKUP (locals mid) ltp) as [[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as <-;exists i,j,k,l,(cw-fw)%w;split.
- unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
- unfold has_word;rewrite End,FLOOKUP_pan_res_var_thm;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1e1.

Module Qz1e2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qz100 Qzda.
Local Opaque evaluate.
Import lemmas.
Import Qz109 Qz101 Qz10a Qz100 Qz10b Qzdd Qzdb Qz1.
Import SourceSemantics.
Import Qz5.
Local Opaque guest_table.
Import Qz1df.
Import asm.
Import Qz1e0.
Import Qz1e1 Qz7f Qzc Qz10 Qz18 Qz16 Qzb3.
Definition correction_guard (negative:bool) :exp 64 :=
let z:=panLang.Const(n2w 0) in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma guard_witness {F} neg (s:state 64 F) v : eval s (correction_guard neg)=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s c_key w /\ 0<w2n w.
Proof.
destruct neg;cbn [correction_guard eval];destruct (FLOOKUP (locals s) c_key) as [[[w]| | ]|] eqn:W;try discriminate;
intros [= <-] NZ;exists w;split;try exact W;destruct (N.eq_dec (w2n w) 0) as [Z|];try lia.
all:assert (w=n2w 0) as -> by (apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition correction_body (negative:bool):=if negative then add_correction else sub_correction.
Definition correction_rank (negative:bool) (w:word 64) r:=if negative then
2*debt w+add_phase quad_modulus p256_modulus r else 2*w2n w+sub_phase p256_modulus r.
Definition correction_limit:=2*radix+3.
Lemma rank_room neg w r:1+correction_rank neg w r<correction_limit.
Proof.
unfold correction_limit,correction_rank,debt,add_phase,sub_phase;pose proof (w2n_lt w) as B;change (w2n w<radix) in B;
destruct neg,(w2n w=?0),(r<?quad_modulus-p256_modulus),(r<?p256_modulus);lia.
Qed.
Definition correction_inv {F} neg (s:state 64 F) n:=mapped s /\ (n=correction_limit \/ exists a b c d w,
holds_limbs s r_key [a;b;c;d] /\ has_word s c_key w /\ n=1+correction_rank neg w (limbs_value [a;b;c;d])).
Theorem correction_budget {F} neg price : @fine_budget F statement_steps (correction_body neg) price ->
let loop:=While (correction_guard neg) (correction_body neg) in
@fine_budget F statement_steps loop (statement_steps loop+(statement_steps loop+price)*correction_limit).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply (ranked_fine_work statement_steps _ _ (correction_inv neg) price);[|exact (conj Map (or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u [M I] G NZ Clock E good;split;[intro h;exact (Paid (dec_clock st) out u h M E good)|].
destruct (guard_witness _ _ _ G NZ) as (w & W & Pos).
assert (Npos:0<n) by (destruct I as [->|(a & b & c & d & cw & R & C & ->)];[unfold correction_limit|];lia).
destruct out as [out|];[destruct out|];try exact Npos.
- exfalso;apply (no_continue_checked (correction_body neg) ltac:(destruct neg;reflexivity) _ _ E).
- assert (M':mapped u) by exact (mapped_preserved _ _ _ _ E (M:mapped (dec_clock st))).
destruct I as [->|(a & b & c & d & cw & R & C & ->)].
+ assert (V:ready u) by (destruct neg;[exact (add_ready (dec_clock st) u _ (proj1 M) W E)|exact (sub_ready (dec_clock st) u _ (proj1 M) W E)]).
destruct V as (i & j & k' & l & w' & Rt & Wt).
exists (1+correction_rank neg w' (limbs_value [i;j;k';l]));split;[apply rank_room|split;[exact M'|right;do 5 eexists;eauto]].
+ assert (cw=w) as -> by (unfold has_word in C,W;rewrite C in W;now injection W).
assert (D:exists i j k' l w',holds_limbs u r_key [i;j;k';l] /\ has_word u c_key w' /\
correction_rank neg w' (limbs_value [i;j;k';l])<correction_rank neg w (limbs_value [a;b;c;d])).
{ destruct neg;[exact (add_iteration (dec_clock st) u _ _ _ _ _ (proj1 M) R W Pos E)|exact (sub_iteration (dec_clock st) u _ _ _ _ _ (proj1 M) R W Pos E)]. }
destruct D as (i & j & k' & l & w' & Rt & Wt & Lt).
exists (1+correction_rank neg w' (limbs_value [i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
Qed.
End Qz1e2.

Module Qz1e3.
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
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5 Qz18.
Import Qzdb Qzdc.
Import Qzdd Qz101 Qz108 Qzd5.
Import Qz109 Qz102.
Import Qz10a Qzc Qz7f Qzcb Qzb6 Qzd7.
Local Opaque evaluate guest_table.
Import Qz120 Qz13a Qzc8 Qz76.
Import Qzc9 Qzcf Qz80.
Import Qz13d.
Import Qz143 Qz1e2 Qz18 Qzc7 Qz7f Qzc Qz10.
Definition reduction_seed:=add_with_ticks bn_table (strlit "p256_fp_reduce").
Definition correction_extra c (g:exp 64) b:=option_map (fun cost=>(statement_steps (While g b)+cost)*correction_limit) (normal_quote c b).
Definition reduction_tail d:=let p:=function_body d in suffix_at (prefix_length p) p.
Definition reduction_quote c d:=let p:=function_body d in sum_grades (prefix_price c (prefix_length p) p)
(normal_quote_using (correction_extra c) c (reduction_tail d)).
Lemma actual_correction {F} c neg n : @normal_env F c ->
correction_extra c (correction_guard neg) (correction_body neg)=Some n ->
@fine_budget F statement_steps (While (correction_guard neg) (correction_body neg))
(statement_steps (While (correction_guard neg) (correction_body neg))+n).
Proof.
intros env;unfold correction_extra;destruct (normal_quote c (correction_body neg)) as [price|] eqn:Q;[|discriminate].
intros [= <-];exact (correction_budget neg price (@normal_quote_sound F _ env _ _ Q)).
Qed.
Lemma reduction_sound {F} c d n : @normal_env F c -> (d=guestFn_p256_fp_mul \/ d=guestFn_p256_fp_sqr) ->
reduction_quote c d=Some n -> @fine_budget F statement_steps (function_body d) n.
Proof.
intros env choice;unfold reduction_quote;destruct (prefix_price c _ _) as [a|] eqn:A,(normal_quote_using _ _ _) as [b|] eqn:B;try discriminate.
intros [= <-];apply (@prefix_price_sound F _ env _ _ _ A b).
refine (@normal_quote_using_sound F _ _ env _ _ _ B).
destruct choice as [->| ->].
all: repeat split;first [exact (@actual_correction F c true _ env)|exact (@actual_correction F c false _ env)|intro q;first [exact (@actual_correction F c true q env)|exact (@actual_correction F c false q env)]].
Qed.
Definition p256_mul_work:=9112691572412518501134.
Definition p256_sqr_work:=9112691572412518500836.
Example checked_reduction_prices :
(reduction_quote (normal_lookup reduction_seed) guestFn_p256_fp_mul,reduction_quote (normal_lookup reduction_seed) guestFn_p256_fp_sqr)=
(Some p256_mul_work,Some p256_sqr_work).
Proof. vm_compute;reflexivity. Qed.
Import Qzdb Qz109.
Definition reduction_table:=reduction_seed |+ (strlit "p256_fp_mul",p256_mul_work) |+ (strlit "p256_fp_sqr",p256_sqr_work).
Local Opaque bn_table reduction_quote normal_lookup.
Lemma reduction_table_sound {F} : @normal_env F (normal_lookup reduction_table).
Proof.
assert (env:@normal_env F (normal_lookup reduction_seed)) by (apply add_with_ticks_sound,bn_table_sound).
assert (M:FLOOKUP guest_table (strlit "p256_fp_mul")=Some(quad_params,(function_body guestFn_p256_fp_mul,quad_shape))) by (vm_compute;reflexivity).
assert (S:FLOOKUP guest_table (strlit "p256_fp_sqr")=Some([(strlit "a",quad_shape)],(function_body guestFn_p256_fp_sqr,quad_shape))) by (vm_compute;reflexivity).
pose proof (@put_body_bound F reduction_seed _ _ _ _ _ env M (@reduction_sound F _ _ _ env (or_introl eq_refl) (f_equal fst checked_reduction_prices))) as mid.
exact (@put_body_bound F _ _ _ _ _ _ mid S (@reduction_sound F _ _ _ env (or_intror eq_refl) (f_equal snd checked_reduction_prices))).
Qed.
End Qz1e3.

Module Qz1e4.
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
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5 Qz18.
Import Qzdb Qzdc.
Import Qzdd Qz101 Qz108 Qzd5.
Import Qz109 Qz102.
Import Qz10a Qzc Qz7f Qzcb Qzb6 Qzd7.
Local Opaque evaluate guest_table.
Import Qz120 Qz13a Qzc8 Qzc7 Qz76.
Import Qzc9 Qzcf Qz80.
Import Qz1e3.
Definition p256_seed := List.fold_left add_with_ticks
(List.map strlit ["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"]) reduction_table.
Definition p256_table := List.fold_left add_with_ticks (List.map strlit ["p256_verify";"pre_p256verify"])
(add_down p256_seed (strlit "p256_ec_mul2")).
Lemma p256_table_sound {F} : @normal_env F (normal_lookup p256_table).
Proof.
apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)).
apply add_down_sound,(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)),reduction_table_sound.
Qed.
End Qz1e4.

Module Qz1e5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz18 Qz141 Qz7f Qz80 Qz10 Qzc Qzcb Qzc8 Qz1e4 Qzdc Qz101 Qz102.
Definition bls_loop key aux:=While (half_guard key) (bls_half_body key aux).
Definition zero_six:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma zero_six_digits a b c d e f:limbs_value [a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=zero_six.
Proof. cbn [limbs_value];intro Z;unfold zero_six;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change (w2n w=0);lia end. Qed.
Lemma bls_zero_timeout {F} key aux (s:state 64 F) : key<>aux -> code s=guest_table ->
holds_limbs s key zero_six -> has_six s aux -> fst(evaluate(bls_loop key aux,s))=Some TimeOut.
Proof.
intros D;remember (clock s) as n eqn:Eq;revert s Eq;induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert (G:eval st (half_guard key)=Some(ValWord(n2w 1))) by (unfold holds_limbs in A;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold bls_loop;rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;cbn [ValWord bool_decide negb].
destruct (clock st=?0) eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct (evaluate(bls_half_body key aux,dec_clock st)) as [r u] eqn:Run.
destruct (classical_dec (r=Some TimeOut)) as [->|Ok];[reflexivity|].
destruct (bls_half_iteration (dec_clock st) u _ _ _ _ _ _ _ _ _ D Code A X Run Ok) as (-> & Z & Y & _).
pose proof (evaluate_clock _ _ _ _ Run) as Bound;cbn [dec_clock set_clock clock] in Bound.
exact (IH (clock u) ltac:(lia) u eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code) Z Y).
Qed.
Lemma six_even_guard {F} (s:state 64 F) key a b c d e f :
holds_limbs s key [a;b;c;d;e;f] ->
eval s (half_guard key)=Some(ValWord(cmp_bit(N.even(limbs_value [a;b;c;d;e;f])))).
Proof.
intro H;unfold holds_limbs in H;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(ValWord(if bool_decide(word_and a (n2w 1)=n2w 0) then n2w 1 else n2w 0))=
Some(ValWord(cmp_bit(N.even(limbs_value [a;b;c;d;e;f]))))).
change (limbs_value [a;b;c;d;e;f]) with (w2n a+18446744073709551616*limbs_value [b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change (N.even 18446744073709551616) with true;rewrite Bool.orb_true_l.
assert (Mask:word_and a (n2w 1)=(if N.even(w2n a) then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change (n2w (N.land (w2n a) 1)=(if N.even(w2n a) then n2w 0 else n2w 1):>word 64);destruct (w2n a) as [|[p|p|]];reflexivity. }
rewrite Mask;destruct (N.even(w2n a));reflexivity.
Qed.
Definition bls_shift_inv {F} key aux (s:state 64 F) n:=mapped s /\ has_six s aux /\ exists a b c d e f,
holds_limbs s key [a;b;c;d;e;f] /\ 0<limbs_value [a;b;c;d;e;f] /\ n=N.log2(limbs_value [a;b;c;d;e;f]).
Lemma bls_positive_work {F} key aux price : key<>aux -> @fine_budget F statement_steps (bls_half_body key aux) price ->
forall (s:state 64 F) r t k n,bls_shift_inv key aux s n -> evaluate(bls_loop key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (bls_loop key aux) s=Some k ->
k<=statement_steps (bls_loop key aux)+(statement_steps (bls_loop key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply (ranked_fine_work statement_steps _ _ (bls_shift_inv key aux) price);[|exact I|exact E|exact nt|exact W].
intros st z v o u (M & X & a & b & c & d & e & f & A & P & ->) G NZ Clock B ok.
split;[intro h;exact (Paid (dec_clock st) _ _ h M B ok)|].
destruct (bls_half_iteration (dec_clock st) u key aux _ _ _ _ _ _ _ D (proj1 M) A X B ok) as (-> & Post & Y & Keep).
rewrite (six_even_guard _ _ _ _ _ _ _ _ A) in G.
destruct (N.even(limbs_value [a;b;c;d;e;f])) eqn:Ev;[|change (Some(ValWord(n2w 0))=Some(ValWord v)) in G;injection G as <-;contradiction].
assert (1<limbs_value [a;b;c;d;e;f]) by (destruct (limbs_value [a;b;c;d;e;f]) as [|[p|p|]];try discriminate Ev;lia).
destruct (half_log_decreases _ H) as [Pos Less].
exists (N.log2(N.div2(limbs_value [a;b;c;d;e;f])));split;[exact Less|].
split;[exact (mapped_preserved _ _ _ _ B M)|split;[exact Y|]].
exists (half_word a b),(half_word b c),(half_word c d),(half_word d e),(half_word e f),(word_lsr f 1).
split;[exact Post|];change (0<limbs_value(half_limbs [a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value [a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs [a;b;c;d;e;f])));rewrite half_limbs_value;auto.
Qed.
Definition bls_half_price c key aux :=
option_map (fun cost=>let g:=statement_steps(bls_loop key aux) in g+(g+cost)*383) (normal_quote c (bls_half_body key aux)).
Theorem bls_half_price_sound {F} c key aux price: @normal_env F c -> key<>aux -> bls_half_price c key aux=Some price ->
forall (s:state 64 F),mapped s -> has_six s key -> has_six s aux -> work_at s (bls_loop key aux) price.
Proof.
intros env D Q s M (a & b & h & d & e & f & A) X.
destruct (N.eq_dec (limbs_value [a;b;h;d;e;f]) 0) as [Z|P].
- rewrite (zero_six_digits _ _ _ _ _ _ Z) in A;pose proof (bls_zero_timeout _ _ _ D (proj1 M) A X) as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold bls_half_price in Q;destruct (normal_quote _ _) as [cost|] eqn:B;[|discriminate Q];injection Q as <-.
intros r t k E nt W;set (n:=N.log2(limbs_value [a;b;h;d;e;f])).
assert (I:bls_shift_inv key aux s n) by (split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof (bls_positive_work key aux cost D (@normal_quote_sound F _ env _ _ B) s r t k n I E nt W) as Paid.
set (g:=statement_steps(bls_loop key aux));change (k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change (g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof (limbs_below_modulus [a;b;h;d;e;f]) as R;change (limbs_value [a;b;h;d;e;f]<2^384) in R.
assert (Pos:0<limbs_value [a;b;h;d;e;f]) by lia;apply (proj1 (N.log2_lt_pow2 _ _ Pos)) in R;unfold n;lia.
Qed.
Import Qzc7.
End Qz1e5.

Module Qz1e6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz18 Qz141 Qz7f Qz80 Qz10 Qzc Qzcb Qzc8 Qz1e4 Qzdc Qz101 Qz102.
Import Qz1e5.
Theorem bls_half_loop_normal {F} key aux (s t:state 64 F) a b c d e f :
key<>aux -> code s=guest_table -> holds_limbs s key [a;b;c;d;e;f] -> has_six s aux ->
evaluate(bls_loop key aux,s)=(None,t) ->
exists i j k l m o,holds_limbs t key [i;j;k;l;m;o] /\ halves_to (limbs_value [a;b;c;d;e;f]) (limbs_value [i;j;k;l;m;o]) /\
has_six t aux /\ other_locals key aux s t.
Proof.
intro D;remember (clock s) as n eqn:Eq;revert s t a b c d e f Eq.
induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold bls_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (six_even_guard _ _ _ _ _ _ _ _ H) in E.
destruct (N.even(limbs_value [a;b;c;d;e;f])) eqn:G;cbn [cmp_bit ValWord bool_decide negb] in E.
2:{ injection E as <-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct (clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct (evaluate(bls_half_body key aux,dec_clock s)) as [r u] eqn:B.
assert (nt:r<>Some TimeOut) by (intros ->;discriminate E).
destruct (bls_half_iteration (dec_clock s) u _ _ _ _ _ _ _ _ _ D Code H A B nt) as [-> [W [Au Keep]]].
pose proof (evaluate_clock _ _ _ _ B) as bound;cbn [dec_clock set_clock clock] in bound.
destruct (IH (clock u) ltac:(lia) u t (half_word a b) (half_word b c) (half_word c d) (half_word d e) (half_word e f) (word_lsr f 1)
eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ B) Code) W Au E)
as (i & j & k & l & m & o & Ht & Step & At & Tail).
exists i,j,k,l,m,o;split;[exact Ht|];split.
- apply strip_even;[exact G|];change (halves_to (limbs_value(half_limbs [a;b;c;d;e;f])) (limbs_value [i;j;k;l;m;o])) in Step.
rewrite half_limbs_value in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End Qz1e6.

Module Qz1e7.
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
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5.
Import Qzdb Qzcb.
Import Qz102 Qzdc Qz7f Qz18 Qzc8 Qzc7 Qz80 Qz76 Qzc Qz107 Qz7c.
Import Qz108 Qz141 Qz1e5 Qz1e6 Qz1e4.
Definition bls_step_body:=outer_step guestFn_bls_fp_inv_raw.
Definition bls_first_exit:=seq_head bls_step_body.
Definition bls_second_exit:=seq_head(seq_tail 1 bls_step_body).
Definition bls_update:=seq_tail 4 bls_step_body.
Lemma bls_body_eq:bls_step_body=Seq bls_first_exit (Seq bls_second_exit
(Seq (bls_loop u_key x1_key) (Seq (bls_loop v_key x2_key) bls_update))).
Proof. reflexivity. Qed.
Definition bls_step_quotes := (normal_quote (normal_lookup p256_table) bls_first_exit,
normal_quote (normal_lookup p256_table) bls_second_exit,bls_half_price (normal_lookup p256_table) u_key x1_key,bls_half_price (normal_lookup p256_table) v_key x2_key,
normal_quote (normal_lookup p256_table) bls_update).
Definition bls_iteration_quote :=
match bls_step_quotes with (Some a,Some b,Some c,Some d,Some e)=>Some (1+(a+(1+(b+(1+(c+(1+(d+e))))))))
| _=>None end.

Lemma keep_six_after {F} key aux (s t:state 64 F) name : other_locals key aux s t ->
name<>key -> name<>aux -> has_six s name -> has_six t name.
Proof. intros K D E (a & b & c & d & e & f & V);exists a,b,c,d,e,f;unfold holds_limbs;rewrite K by assumption;exact V. Qed.
Local Opaque p256_table normal_lookup normal_quote bls_half_price.
Theorem bls_iteration_quote_sound {F} price : bls_iteration_quote=Some price ->
forall (s:state 64 F),mapped s -> has_six s u_key -> has_six s v_key -> has_six s x1_key ->
has_six s x2_key -> Qzcb.work_at s bls_step_body price.
Proof.
intros Q s M U V X Y;unfold bls_iteration_quote,bls_step_quotes in Q.
destruct (normal_quote _ bls_first_exit) as [a|] eqn:A;[|discriminate Q].
destruct (normal_quote _ bls_second_exit) as [b|] eqn:B;[|discriminate Q].
destruct (bls_half_price (normal_lookup p256_table) u_key x1_key) as [c|] eqn:C;[|discriminate Q].
destruct (bls_half_price (normal_lookup p256_table) v_key x2_key) as [d|] eqn:D;[|discriminate Q].
destruct (normal_quote _ bls_update) as [e|] eqn:E;[|discriminate Q].
injection Q as <-;rewrite bls_body_eq;apply seq_after_work.
- intros r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ A s r t k M).
- intros t T;rewrite (guard_normal_same bls_first_exit eq_refl s t T);apply seq_after_work.
+ intros r u k;exact (@normal_quote_sound F _ p256_table_sound _ _ B s r u k M).
+ intros u T2;rewrite (guard_normal_same bls_second_exit eq_refl s u T2);apply seq_after_work.
* exact (@bls_half_price_sound F _ u_key x1_key _ p256_table_sound ltac:(discriminate) C s M U X).
* intros mid Run;destruct U as (i & j & k & l & m & n & Us).
destruct (bls_half_loop_normal u_key x1_key s mid i j k l m n ltac:(discriminate)
(proj1 M) Us X Run) as (i' & j' & k' & l' & m' & n' & Ui & Half & X' & Keep).
pose proof (mapped_preserved _ _ _ _ Run M) as Mmid.
apply seq_after_work.
-- apply (@bls_half_price_sound F _ v_key x2_key _ p256_table_sound ltac:(discriminate) D mid Mmid).
all:eapply keep_six_after;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact (@normal_quote_sound F _ p256_table_sound _ _ E last r t' k0 (mapped_preserved _ _ _ _ R Mmid)).
Qed.
End Qz1e7.

Module Qz1e8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz141 Qzdd.
Import Qz142 Qz101 Qzd5 Qz102.
Import Qz1de Qz1e7 Qz108.
Definition bls_side key other aux aux2 tmp:= DecCall tmp seven_shape (strlit "bls_fp_sub_raw") (limb_args key other)
(Seq (Assign Local key (low_six tmp)) (panLang.Call (Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma bls_side_effect {F} (s t:state 64 F) key other aux aux2 tmp a b :
key<>tmp -> aux<>tmp -> key<>aux -> code s=guest_table -> six_number s key a -> six_number s other b -> b<=a ->
evaluate(bls_side key other aux aux2 tmp,s)=(None,t) ->
six_number t key (a-b) /\ has_six t aux /\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold bls_side in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & last & A & L & Sub & Tail & End).
destruct (@bls_difference_contract F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le) as (i & j & k & l & m & n & carry & -> & Eq).
set (entry:=set_var tmp (packed[i;j;k;l;m;n;carry]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry tmp [i;j;k;l;m;n;carry]) by (unfold holds_limbs,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite (low_six_eval _ _ _ _ _ _ _ _ _ V) in Tail.
destruct (is_valid_value _ _ _ _);[|discriminate Tail].
set (mid:=set_var key (six i j k l m n) entry) in *.
destruct (updated_local mid last _ _ _ Tail) as (vs & pc & ls2 & shape & value & z & Args & Lookup & Diff & Loc).
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Sub) Code).
rewrite Cm in Lookup;assert (D:FLOOKUP guest_table (strlit "bls_fp_sub")=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(function_body guestFn_bls_fp_sub,six_shape))) by (vm_compute;reflexivity).
rewrite (lookup_actual _ _ _ _ _ _ _ _ _ D Lookup) in Diff.
destruct (bls_sub_six (set_locals ls2 (dec_clock mid)) z value Cm Diff) as (p0 & p1 & p2 & p3 & p4 & p5 & ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct (decide _);congruence || reflexivity|].
intros z0 K A0;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid,entry;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence.
Qed.
End Qz1e8.

Module Qz1e9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz141 Qzdd.
Import Qz142 Qz101 Qzd5 Qz102.
Import Qz1de Qz1e7 Qz108.
Import Qz1e8.
Import asm.
Definition bls_values {F} (s:state 64 F) a b:=six_number s u_key a /\ six_number s v_key b /\ has_six s x1_key /\ has_six s x2_key.
Lemma transfer_six_number {F} (s t:state 64 F) k n : FLOOKUP(locals t) k=FLOOKUP(locals s) k -> six_number s k n -> six_number t k n.
Proof. intros Eq (a & b & c & d & e & f & H & V);exists a,b,c,d,e,f;split;[unfold holds_limbs;rewrite Eq;exact H|exact V]. Qed.
Lemma transfer_six {F} (s t:state 64 F) k : FLOOKUP(locals t) k=FLOOKUP(locals s) k -> has_six s k -> has_six t k.
Proof. intros Eq (a & b & c & d & e & f & H);exists a,b,c,d,e,f;unfold holds_limbs;rewrite Eq;exact H. Qed.
Lemma transfer_bls {F} (s t:state 64 F) a b :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t) k=FLOOKUP(locals s) k) ->
bls_values s a b -> bls_values t a b.
Proof.
intros Loc (U & V & X & Y);repeat split;
first [eapply transfer_six_number;[apply Loc;discriminate|eassumption]|eapply transfer_six;[apply Loc;discriminate|eassumption]].
Qed.
Definition bls_select : prog 64 :=If (Cmp asm.Equal (Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(bls_side u_key v_key x1_key x2_key (strlit "d")) (bls_side v_key u_key x2_key x1_key (strlit "e")).
Lemma bls_update_eq : bls_update=DecCall (strlit "ult") One (strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key] bls_select.
Proof. reflexivity. Qed.
Local Opaque guest_table evaluate.
Theorem bls_update_decreases {F} (s t:state 64 F) a b : code s=guest_table ->
bls_values s a b -> N.odd a=true -> N.odd b=true -> evaluate(bls_update,s)=(None,t) ->
exists i j,bls_values t i j /\ inverse_rank i j<inverse_rank a b.
Proof.
intros Code I Oa Ob E;rewrite bls_update_eq in E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & w & u & last & A & L & C & Branch & End).
destruct I as (U & V & X & Y).
pose proof (@bls_compare_contract F s u_key v_key a b args p ls sh w u Code U V A L C) as ->.
set (entry:=set_var (strlit "ult") (ValWord(cmp_bit(a<?b))) (set_locals (locals s) u)) in *.
assert (Mid:bls_values entry a b).
{ eapply (transfer_bls s);[|repeat split;assumption].
intros k D;unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (Out:forall n m,bls_values last n m -> bls_values t n m).
{ intros n m;apply transfer_bls;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct (decide _);congruence. }
assert (Code':code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ C) Code).
destruct Mid as (U' & V' & X' & Y').
unfold bls_select in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body eval] in Branch.
assert (G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(cmp_bit(a<?b)))) by
(unfold entry;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct (a<?b) eqn:Ord;cbn [cmp_bit ValWord asm.word_cmp bool_decide negb] in Branch.
- apply N.ltb_lt in Ord.
destruct (bls_side_effect entry last v_key u_key x2_key x1_key (strlit "e") b a ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Code' V' U' ltac:(lia) Branch) as [New [Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+ eapply transfer_six_number;[apply Keep;discriminate|exact U'].
+ exact New.
+ eapply transfer_six;[apply Keep;discriminate|exact X'].
+ exact Coeff.
+ unfold inverse_rank;apply N.add_lt_mono_l,odd_difference_rank;assumption || lia.
- apply N.ltb_ge in Ord.
destruct (bls_side_effect entry last u_key v_key x1_key x2_key (strlit "d") a b ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Code' U' V' Ord Branch) as [New [Coeff Keep]].
exists (a-b),b;split;[apply Out;repeat split|].
+ exact New.
+ eapply transfer_six_number;[apply Keep;discriminate|exact V'].
+ exact Coeff.
+ eapply transfer_six;[apply Keep;discriminate|exact Y'].
+ unfold inverse_rank;apply N.add_lt_mono_r,odd_difference_rank;assumption.
Qed.
End Qz1e9.

Module Qz1ea.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz141 Qzdd.
Import Qz142 Qz101 Qzd5 Qz102.
Import Qz1de Qz1e7 Qz108.
Import Qz1e8.
Import asm.
Import Qzb6 Qz1e9 Qz1e5 Qz1e6 Qz11c Qzb3 Qz7f Qzc Qz18 Qzcb Qz80.
Lemma bls_numeric_half {F} key aux (s t:state 64 F) a : key<>aux -> code s=guest_table ->
six_number s key a -> has_six s aux -> evaluate(bls_loop key aux,s)=(None,t) ->
exists n,six_number t key n /\ N.odd n=true /\ inverse_operand_rank n<=inverse_operand_rank a /\ has_six t aux /\ other_locals key aux s t.
Proof.
intros D Code (i & j & k & l & m & n & A & <-) X E.
destruct (bls_half_loop_normal key aux s t i j k l m n D Code A X E) as (a & b & c & d & e & f & V & Step & Xt & Keep).
destruct (halves_properties _ _ Step) as [P [Odd Bound]];exists (limbs_value [a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem bls_back {F} (s t:state 64 F) a b :
code s=guest_table -> bls_values s a b -> evaluate(bls_step_body,s)=(None,t) ->
exists i j,bls_values t i j /\ inverse_rank i j<inverse_rank a b.
Proof.
intros Code (U & V & X & Y) E;rewrite bls_body_eq in E.
destruct (sequence_normal _ _ _ _ E) as (st & Fst & E1);rewrite (guard_normal_same bls_first_exit eq_refl s st Fst) in E1.
destruct (sequence_normal _ _ _ _ E1) as (st2 & Snd & E2);rewrite (guard_normal_same bls_second_exit eq_refl s st2 Snd) in E2.
destruct (sequence_normal _ _ _ _ E2) as (mid & Uloop & E3).
destruct (sequence_normal _ _ _ _ E3) as (last & Vloop & Tail).
destruct (bls_numeric_half u_key x1_key s mid a ltac:(discriminate)
Code U X Uloop) as (i & Ui & Oi & Li & Xm & Keep).
assert (Cm:code mid=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Uloop) Code).
assert (Vm:six_number mid v_key b) by (eapply transfer_six_number;[apply Keep;discriminate|exact V]).
assert (Ym:has_six mid x2_key) by (eapply transfer_six;[apply Keep;discriminate|exact Y]).
destruct (bls_numeric_half v_key x2_key mid last b ltac:(discriminate)
Cm Vm Ym Vloop) as (j & Vj & Oj & Lj & Yt & Keep2).
assert (I:bls_values last i j).
{ repeat split;try assumption;first [eapply transfer_six_number;[apply Keep2;discriminate|eassumption]|
eapply transfer_six;[apply Keep2;discriminate|eassumption]]. }
destruct (bls_update_decreases last t i j (eq_trans (evaluate_code_invariant _ _ _ _ Vloop) Cm) I Oi Oj Tail)
as (n & m & Out & Less);exists n,m;split;[exact Out|unfold inverse_rank in *;lia].
Qed.

Definition bls_outer_loop :=While (panLang.Const (n2w 1)) bls_step_body.
Definition bls_outer_inv {F} (s:state 64 F) n :=mapped s /\ exists a b,bls_values s a b /\ n=1+inverse_rank a b.
Lemma number_six {F} (s:state 64 F) key n : six_number s key n -> has_six s key.
Proof. intros (a & b & c & d & e & f & H & V);exists a,b,c,d,e,f;exact H. Qed.
Lemma six_width {F} (s:state 64 F) key n : six_number s key n -> n<2^384.
Proof. intros (a & b & c & d & e & f & H & <-);exact (limbs_below_modulus [a;b;c;d;e;f]). Qed.
Lemma bls_no_continue {F} : forall s t:state 64 F,evaluate(bls_step_body,s)<>(Some panSem.Continue,t).
Proof.
rewrite bls_body_eq;repeat apply seq_no_continue;
first [apply guarded_no_continue;reflexivity|apply while_catches_continue|apply no_continue_checked;reflexivity].
Qed.
Local Opaque bls_iteration_quote.
Lemma bls_outer_loop_work {F} price : bls_iteration_quote=Some price -> forall (s:state 64 F) n,
bls_outer_inv s n -> work_at s bls_outer_loop (statement_steps bls_outer_loop+(statement_steps bls_outer_loop+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply (ranked_fine_work statement_steps _ _ (@bls_outer_inv F) price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u (M & a & b & Inv & ->) G NZ Clock Run ok.
split.
- destruct Inv as (U & V & X & Y).
intro j;exact (@bls_iteration_quote_sound F price Q (dec_clock st) M (number_six _ _ _ U) (number_six _ _ _ V) X Y z u _ Run ok).
- destruct z as [z|].
+ destruct z;try lia;exfalso;exact (bls_no_continue _ _ Run).
+ destruct (bls_back (dec_clock st) u _ _ (proj1 M) Inv Run) as (i & j & Next & Less).
exists (1+inverse_rank i j);split;[lia|];split;[exact (mapped_preserved _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition bls_outer_loop_quote :=option_map (fun p=>let g:=statement_steps bls_outer_loop in g+(g+p)*1535) bls_iteration_quote.
Theorem bls_outer_loop_quote_sound {F} n : bls_outer_loop_quote=Some n -> forall (s:state 64 F) a b,
mapped s -> bls_values s a b -> work_at s bls_outer_loop n.
Proof.
intros Q s a b M I r t k E nt W;unfold bls_outer_loop_quote in Q.
destruct bls_iteration_quote as [p|] eqn:P;[|discriminate Q];injection Q as <-.
assert (Inv:bls_outer_inv s (1+inverse_rank a b)) by (split;[exact M|exists a,b;auto]).
pose proof (@bls_outer_loop_work F p P s _ Inv r t k E nt W) as Bound.
destruct I as [U [V _]];pose proof (inverse_width_rank 384 a b ltac:(lia) (six_width _ _ _ U) (six_width _ _ _ V)) as Cap.
set (g:=statement_steps bls_outer_loop) in *;change (inverse_rank a b<=1534) in Cap.
change (k<=g+(g+p)*1535);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qz1ea.

Module Qz1eb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz141 Qzdd.
Import Qz142 Qz101 Qzd5 Qz102.
Import Qz1de Qz1e7 Qz108.
Import Qz1e8.
Import asm.
Import Qzb6 Qz1e9 Qz1e5 Qz1e6 Qz11c Qzb3 Qz7f Qzc Qz18 Qzcb Qz80.
Import Qz1e4 Qz1ea Qz120 Qz61 Qz107 Qz11 Qzc7 Qzc8.
Definition bls_routine :=function_body guestFn_bls_fp_inv_raw.
Definition bls_entry_tail:=match bls_routine with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition bls_zero_test :=seq_head bls_entry_tail.
Definition bls_initializers :=seq_tail 1 bls_entry_tail.
Definition bls_after_loop :=seq_tail 1 (drop_declarations bls_initializers).
Definition bls_zero_fn:=function_body guestFn_bls_fp_is_zero.
Definition bls_routine_quote :=match normal_quote (normal_lookup p256_table) bls_zero_fn,
normal_quote (normal_lookup p256_table) bls_zero_test, bls_outer_loop_quote,
normal_quote (normal_lookup p256_table) bls_after_loop with
| Some a,Some b,Some c,Some d=>Some (statement_steps bls_routine+(a+(1+(b+declaration_work bls_initializers (1+(c+d))))))|_,_,_,_=>None end.

Lemma shape_is_six (v0:v 64):shape_of v0=six_shape -> six_words v0.
Proof.
destruct v0 as [|vs|];try discriminate;intro H.
do 6 (let x:=fresh "x" in destruct vs as [|x vs];[discriminate H|];destruct x as [[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma bls_init_ready {F} (s:state 64 F) (P:state 64 F->Prop) : mapped s ->
(forall u a b,mapped u -> bls_values u a b -> P u) -> checked_declarations s bls_initializers P.
Proof.
intros M use;cbn [bls_initializers seq_tail bls_entry_tail bls_routine function_body guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct (shape_is_six v Sv) as (a & b & c & d & e & f & ->).
destruct (shape_is_six w Sw) as (h & k & l & m & n & o & ->).
injection Iv as <-;injection Jv as <-.
apply (use _ (limbs_value [a;b;c;d;e;f]) (limbs_value [h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists (n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists (n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold holds_limbs;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque p256_table normal_lookup normal_quote bls_outer_loop_quote.
Lemma bls_routine_quote_sound {F} price : bls_routine_quote=Some price ->
forall (s:state 64 F),mapped s ->
Qzcb.work_at s bls_routine price.
Proof.
intros Q s M;unfold bls_routine_quote in Q.
destruct (normal_quote _ bls_zero_fn) as [a|] eqn:Z;[|discriminate Q].
destruct (normal_quote _ bls_zero_test) as [b|] eqn:T;[|discriminate Q].
destruct bls_outer_loop_quote as [c|] eqn:Loop;[|discriminate Q].
destruct (normal_quote _ bls_after_loop) as [d|] eqn:D;[|discriminate Q].
injection Q as <-;apply (scoped_cost s (strlit "az") One (strlit "bls_fp_is_zero") [Var Local(strlit "a")] bls_entry_tail a (1+(b+declaration_work bls_initializers (1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert (Decl:FLOOKUP guest_table (strlit "bls_fp_is_zero")=Some([(strlit "a",six_shape)],(bls_zero_fn,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Decl in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split.
- intros r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ Z entry r t k M).
- intros ret u E;set (st:=set_var (strlit "az") ret (set_locals (locals s) u)).
assert (Mu:mapped u) by exact (mapped_preserved _ entry u _ E M).
change (Qzcb.work_at st (Seq bls_zero_test bls_initializers) (1+(b+declaration_work bls_initializers (1+(c+d))))).
apply seq_after_work;[intros r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ T st r t k Mu)|].
intros v Test;rewrite (guard_normal_same bls_zero_test eq_refl st v Test).
apply checked_prefix;apply bls_init_ready;[exact Mu|].
intros mid n m Mm I;change (Qzcb.work_at mid (Seq bls_outer_loop bls_after_loop) (1+(c+d))).
apply seq_after_work;[exact (@bls_outer_loop_quote_sound F _ Loop mid n m Mm I)|].
intros last R r t k;exact (@normal_quote_sound F _ p256_table_sound _ _ D last r t k (mapped_preserved _ _ _ _ R Mm)).
Qed.
Definition bls_inverse_work:=325364813.
Example checked_bls_inverse : bls_routine_quote=Some bls_inverse_work.
Proof. vm_compute;reflexivity. Qed.
Import Qzcf.
Definition bls_inverse_table:=p256_table |+ (strlit "bls_fp_inv_raw",bls_inverse_work).
Lemma bls_inverse_table_sound {F} : @normal_env F (normal_lookup bls_inverse_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "bls_fp_inv_raw")=Some([(strlit "a",six_shape)],(bls_routine,six_shape))) by (vm_compute;reflexivity).
apply (@put_body_bound F p256_table _ _ _ _ _ p256_table_sound D).
intros s r t k M;exact (@bls_routine_quote_sound F _ checked_bls_inverse s M r t k).
Qed.
End Qz1eb.

Module Qz1ec.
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
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import asm.
Import Qzd8 Qzd9 Qzda Qz5 Qz18.
Import Qzdb Qzdc.
Import Qzdd Qz101 Qz108 Qzd5.
Import Qz109 Qz102.
Import Qz10a Qzc Qz7f Qzcb Qzb6 Qzd7.
Local Opaque evaluate guest_table.
Import Qz120 Qz13a Qzc8 Qzc7 Qz76.
Import Qzc9 Qzcf Qz80.
Import Qz1eb.
Definition bls_helpers:=List.map strlit ["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition bls_prices:=List.fold_left add_with_ticks bls_helpers bls_inverse_table.
Lemma bls_prices_sound {F}:@normal_env F (normal_lookup bls_prices).
Proof. apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)),bls_inverse_table_sound. Qed.
End Qz1ec.

Module Qz1ed.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz13 Qzc8 Qzc7 Qz5 Qz3.
Import Ast.
Open Scope N_scope.
Import Qz42.
Import Qz1dd Qzc9 Qzcf Qz1ec Qz13a.
Definition signed_pos key:=Cmp Less (panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma signed_positive_taken {F} key (s:state 64 F) v:
eval s (signed_pos key)=Some(ValWord v) -> v<>n2w 0 -> exists w,has_word s key w /\ 0<w2n w.
Proof.
cbn [signed_pos eval];destruct (FLOOKUP (locals s) key) as [[[w]| | ]|] eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct (N.eq_dec (w2n w) 0) as [Z|];[|lia].
assert (w=n2w 0) as -> by (apply word_eq_w2n;exact Z);injection A as <-;contradiction nz;reflexivity.
Qed.
Lemma signed_countdown_fine {F} key rest b : framed key rest=true ->
let body:=Seq (subtract_one key) rest in @fine_budget F statement_steps body b ->
let p:=While (signed_pos key) body in forall (s:state 64 F) r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k ->
k<=statement_steps p+(statement_steps p+b)*ordered_index w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) b);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz _ run ok;split.
- intros h H;exact (paid (dec_clock st) res u h Map run ok H).
- destruct (signed_positive_taken _ _ _ G nz) as (w & local & pos).
rewrite (ordered_index_word _ _ _ _ local).
assert (pred:w2n (w-n2w 1)%w=w2n w-1) by (rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change ((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as [exit|];[destruct exit|];try exact pos.
all:pose proof (decrement_then_frame key rest (dec_clock st) u w _ local keep run I) as step;
exists (w2n w-1);split;[lia|split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ step);lia]].
Qed.

Definition modexp_seed m:=add_with_ticks (register_bn_division m) (strlit "bn_mod").
Lemma modexp_seed_sound {F} m:@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (modexp_seed m)).
Proof. intro E;apply add_with_ticks_sound,register_bn_division_sound,E. Qed.
Definition exp_extra c g b:=option_map (fun price=>(statement_steps (While g b)+price)*(dimword 64-1)) (normal_quote c b).
Definition exp_quote c:=normal_quote_using (exp_extra c) c (function_body guestFn_modexp).
Lemma exp_quote_sound {F} c n : @normal_env F c -> exp_quote c=Some n -> @fine_budget F statement_steps (function_body guestFn_modexp) n.
Proof.
intro env;apply normal_quote_using_sound;[exact env|].
cbn [function_body guestFn_modexp body loop_obligations];repeat split.
match goal with |- forall j,exp_extra c ?g (Seq ?head ?tail)=Some j -> _ =>
set (rest:=tail);change head with (subtract_one (strlit "t"));change g with (signed_pos (strlit "t")) end.
intros j;unfold exp_extra;destruct (normal_quote _ _) as [price|] eqn:Q;[|discriminate].
intros [= <-] s r t k M E ok W.
pose proof (signed_countdown_fine (strlit "t") rest price ltac:(reflexivity) (@normal_quote_sound F _ env _ _ Q) s r t k M E ok W) as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold ordered_index.
destruct (FLOOKUP _ _) as [[[w]| | ]|];try apply N.le_0_l;pose proof (w2n_lt w) as Lt;change (w2n w<18446744073709551616) in Lt;change (w2n w<=18446744073709551615);lia.
Qed.
Definition exp_price:=2109106183089924738311444891210203504175570656824480969523461.
Definition exp_table:=modexp_seed bls_prices |+ (strlit "modexp",exp_price).
Example checked_exp_cost:exp_quote (normal_lookup (modexp_seed bls_prices))=Some exp_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque bls_prices exp_quote modexp_seed normal_lookup.
Lemma exp_table_sound {F}:@normal_env F (normal_lookup exp_table).
Proof.
pose proof (@modexp_seed_sound F bls_prices bls_prices_sound) as Env.
assert (D:FLOOKUP guest_table (strlit "modexp")=Some(List.map (fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(function_body guestFn_modexp,One))) by (vm_compute;reflexivity).
exact (@put_body_bound F _ _ _ _ _ _ Env D (@exp_quote_sound F _ _ Env checked_exp_cost)).
Qed.
Definition modexp_table:=add_with_ticks exp_table (strlit "pre_modexp").
Lemma modexp_table_sound {F}:@normal_env F (normal_lookup modexp_table).
Proof. apply add_with_ticks_sound,exp_table_sound. Qed.
End Qz1ed.

Module Qz1ee.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz13a Qz3 Qz5 Qzc Qz10 Qz81 Qz18 Qzc7 Qz80 Qz1 Qzcb Qz1d7.
Open Scope N_scope.
Import Qzb7 Qz1dc Qz1d6 Qz145 Qzcf.
Definition add_counted_call m name:=match FLOOKUP guest_table name with
|Some(_, (body,_))=>match counted_quote(normal_lookup m) 2 body with
| Some n=>m |+ (name,n)|None=>m end |None=>m end.
Lemma add_counted_reached {F} root (s:state 64 F) m name :
reached_env root s (normal_lookup m) -> reached_env root s (normal_lookup(add_counted_call m name)).
Proof.
intro Env;unfold add_counted_call;destruct(FLOOKUP guest_table name) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(reached_put root s m name ps b sh j Env D (reached_counted_quote root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:= scalar_table |+ (strlit "fq12_inv",pre).
Definition check_table pre:=add_counted_call (inverse_table pre)(strlit "bn254_pairing_check").
Definition pairing_table_pre pre:=add_counted_call (check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import Qz1ed.
Local Opaque scalar_table modexp_table normal_lookup guest_table counted_quote.
Lemma inverse_reached_env {F} root (s:state 64 F) inv :
reached_budget root s (function_body guestFn_fq12_inv) inv -> reached_env root s (normal_lookup(inverse_table inv)).
Proof.
intro Inv;apply(reached_put root s scalar_table (strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (function_body guestFn_fq12_inv) One inv).
- intros f ps p rt j D Q;apply everywhere_reached;exact(@scalar_table_sound F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma collected_pairing_env {F} root (s:state 64 F) inv :
reached_budget root s (function_body guestFn_fq12_inv) inv ->reached_env root s (normal_lookup(pairing_table_pre inv)).
Proof. intro Inv;unfold pairing_table_pre,check_table;exact(add_counted_reached root s _ (strlit "pre_alt_bn128_pairing_check") (add_counted_reached root s (inverse_table inv) (strlit "bn254_pairing_check") (inverse_reached_env root s inv Inv))). Qed.

Definition import_quote base imported name p:=match normal_lookup imported name with
|Some n=>normal_quote(normal_lookup(base |+ (name,n)))p|None=>None end.
Lemma import_quote_sound {F} root (s:state 64 F) base imported name args body rt p cap :
reached_env root s (normal_lookup base) ->reached_env root s (normal_lookup imported) ->
FLOOKUP guest_table name=Some(args,(body,rt)) ->import_quote base imported name p=Some cap ->
reached_budget root s p cap.
Proof.
intros Bas Prices D;unfold import_quote;destruct(normal_lookup imported name) as [j|] eqn:Q;[|discriminate].
intro Checked;pose proof(reached_put root s base name args body rt j Bas D (Prices name args body rt j D Q)) as Env.
exact(reached_quote_sound root s _ _ Env p cap (default_loops p) Checked).
Qed.
Example pairing_declaration:FLOOKUP guest_table(strlit "pre_alt_bn128_pairing_check")=
Some([],(function_body guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma modexp_reached_env {F} root (s:state 64 F):reached_env root s (normal_lookup modexp_table).
Proof. intros f args p rt j D Q;apply everywhere_reached;exact(@modexp_table_sound F _ _ _ _ _ D Q). Qed.
Definition all_precompile_work {F} root (s:state 64 F) inv cap
(Inv:reached_budget root s (function_body guestFn_fq12_inv) inv) :=
import_quote_sound root s modexp_table (pairing_table_pre inv) (strlit "pre_alt_bn128_pairing_check")
[] (function_body guestFn_pre_alt_bn128_pairing_check) One pre_body cap
(modexp_reached_env root s) (collected_pairing_env root s inv Inv) pairing_declaration.

Abbreviation inverse_dispatch_quote inv := (import_quote modexp_table (pairing_table_pre inv) (strlit "pre_alt_bn128_pairing_check") pre_body).
Definition inverse_free_dispatch:=24199884344845902238829632352856609983107506262228795842481192904.
Definition bounded_inverse_dispatch:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote (10^65))=
(Some inverse_free_dispatch,Some bounded_inverse_dispatch).
Proof. vm_compute;reflexivity. Qed.


Definition bounded_inverse_dispatch_work {F} root (s:state 64 F)
(Inv:reached_budget root s (function_body guestFn_fq12_inv) (10^65)):=
all_precompile_work root s _ _ Inv (f_equal snd reflected_inverse_quotes).
End Qz1ee.

Module Qz1ef.
Import Base Classical.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import panLang.
Import panSem panProps.
Import ByteCodec HostMemory GasLimit.
Import Parameters SourceSemantics.

Open Scope N_scope.

Lemma host_le_bytes_word (w:word 64):leBytes w=word_to_bytes w false.
Proof.
change(word_to_bytes w false) with (List.map(fun i=>get_byte(n2w i)w false)[0;1;2;3;4;5;6;7]).
unfold leBytes;change(COUNT_LIST 8) with [0;1;2;3;4;5;6;7].
cbn [MAP List.map];unfold get_byte,w2w;rewrite !w2n_lsr.

assert(Z:forall x,(n2w (x mod 256):word8)=n2w x) by (intro x;exact(@n2w_mod 8 x)).
rewrite !Z;reflexivity.
Qed.
Lemma read_length_bytes input:
readHost (guestHostMemory input) (MAP(fun i=>(n2w(inputStart+8)+n2w i:word 64)%w)(COUNT_LIST 8))=
Some(leBytes(n2w(LENGTH input))).
Proof. reflexivity. Qed.
Lemma shared_length_read input:sharedOracle MappedRead (guestHostMemory input) [n2w 0]
(word_to_bytes (n2w(inputStart+8):word 64) false)=Oracle_return (guestHostMemory input)(leBytes(n2w(LENGTH input))).
Proof. unfold sharedOracle;change(wordOfLeBytes(word_to_bytes (n2w(inputStart+8):word 64) false)) with (n2w(inputStart+8):word 64);change(sharedWidth [n2w 0]) with 8;rewrite read_length_bytes;rewrite app_nil_r;reflexivity. Qed.
Theorem host_length_load input vk name (s:state 64 HostMemory):
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s (n2w(inputStart+8)) ->
let addr:word 64:=n2w(inputStart+8) in let bytes:=leBytes(n2w(LENGTH input)) in
exists t,sh_mem_load vk name addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle (guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead)[n2w 0](ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk name (ValWord(n2w(LENGTH input))) s).
Proof.
intros O H Shared addr bytes;unfold sh_mem_load;cbn [N.eqb].
destruct(classical_dec _) as [|Bad];[|contradiction].
unfold call_FFI;rewrite O,H;cbn [sourceOracle];unfold addr;rewrite shared_length_read.
match goal with |-context[negb ?b]=>replace b with false by reflexivity end.
unfold bytes;eexists;split;[reflexivity|];rewrite !host_le_bytes_word;rewrite word_to_bytes_word_of_bytes_64;reflexivity.
Qed.
End Qz1ef.

Module Qz1f0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.

Import list.
Import Qz8c.

Definition pack_lanes:=Qz115.pack_lanes.
Definition pack_words:=Qz115.pack_words.
Definition octet_at (offsets:list N) : exp 64 :=
LoadByte(Op Add (Var Local (strlit "p")::List.map (fun n=>Const(n2w n)) offsets)).
Definition shifted_byte offsets shift := panLang.Shift ast.Lsl (octet_at offsets) (Const(n2w shift)).
Definition four_lanes offsets : list(exp 64) := [octet_at offsets;shifted_byte (offsets++[1]) 8;
shifted_byte (offsets++[2]) 16;shifted_byte (offsets++[3]) 24].
Definition gas_expression : exp 64 := Op Or (four_lanes [412]++
[panLang.Shift ast.Lsl (Op Or (four_lanes [412;4])) (Const(n2w 32))]).
Fixpoint payload_field (p:prog 64) : option (exp 64) :=
match p with
| Store (Op Add [Var Local key;Const off]) e =>if bool_decide(key=strlit "pl" /\ off=n2w 88) then Some e else None
| Seq a b|If _ a b=>match payload_field a with Some x=>Some x|None=>payload_field b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>payload_field q|_=>None end.



Fixpoint word_operands {F} (s:state 64 F) es ws :=
match es,ws with [],[]=>True | e::es',w::ws'=>eval s e=Some(ValWord w) /\ word_operands s es' ws'|_,_=>False end.
Lemma eval_word_op {F} (s:state 64 F) op es ws w :
word_operands s es ws -> wordLang.word_op op ws=Some w -> eval s (Op op es)=Some(ValWord w).
Proof.
intros H OpW;assert (Args:extra.OPT_MMAP (eval s) es=Some(List.map ValWord ws)).
{ clear OpW;revert ws H;induction es as [|e es IH];intros [|x xs] H;cbn [word_operands] in H;try contradiction;[reflexivity|].
cbn [extra.OPT_MMAP];rewrite (proj1 H),(IH _ (proj2 H));reflexivity. }
cbn [eval];rewrite Args.
assert (OK:EVERY (fun x:panSem.v 64=>match x with panSem.Val(panSem.Word _)=>true|_=>false end) (List.map ValWord ws)=true)
by (clear H OpW Args;induction ws;cbn;auto).
rewrite OK.
assert (Same:List.map (fun x:panSem.v 64=>match x with panSem.Val(panSem.Word n)=>n|_=>ARB end) (List.map ValWord ws)=ws)
by (clear H OpW Args OK;induction ws;cbn;congruence).
rewrite Same,OpW;reflexivity.
Qed.
Lemma eval_shift {F} (s:state 64 F) e w k : k<64 -> eval s e=Some(ValWord w) ->
eval s (panLang.Shift ast.Lsl e (Const(n2w k)))=Some(ValWord(word_lsl w k)).
Proof.
intros K E;cbn [eval];rewrite E;cbn [ValWord];unfold wordLang.word_sh;rewrite w2n_n2w,N.mod_small by (change (k<18446744073709551616);lia).
change (dimindex 64) with 64;destruct (N.leb_spec 64 k);[lia|];rewrite Bool.andb_false_r;reflexivity.
Qed.
Definition field_offset (offsets:list N) := fold_right N.add 0 offsets.



Definition four_values (input:InputBlob) at0 : list(word 64) :=
[n2w(byte input at0);word_lsl(n2w(byte input (at0+1))) 8;
word_lsl(n2w(byte input (at0+2))) 16;word_lsl(n2w(byte input (at0+3))) 24].
Lemma byte_bound input i : byte input i<256.
Proof. exact (w2n_lt (nthN i input (n2w 0:word8))). Qed.
Lemma le32_bound input i : le32 input i<4294967296.
Proof. unfold le32;pose proof (byte_bound input i);pose proof (byte_bound input (i+1));pose proof (byte_bound input (i+2));pose proof (byte_bound input (i+3));lia. Qed.
Lemma four_pack input i : FOLDR word_or (n2w 0) (four_values input i)=n2w(le32 input i).
Proof.
pose proof (byte_bound input i);pose proof (byte_bound input (i+1));pose proof (byte_bound input (i+2));pose proof (byte_bound input (i+3)).
cbn [four_values FOLDR];rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));repeat rewrite <-WORD_OR_ASSOC.
Ltac pack k := rewrite (pack_words _ _ k) by (change (dimword 64) with 18446744073709551616 in *;cbn [N.pow];lia).
pack 8;pack 16;pack 24;reflexivity.
Qed.





Definition payload_start (input:InputBlob) :=
let requestStart:=2+le32 input 2 in requestStart+le32 input requestStart.
End Qz1f0.

Module Qz1f1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.

Import list.
Import Qz8c.
Import Qz1f0.
Definition octet_from (key:decname) k : exp 64 :=
LoadByte(if k=?0 then Var Local key else Op Add [Var Local key;Const(n2w k)]).
Definition offset_expression key := Op Or [octet_from key 0;
panLang.Shift ast.Lsl (octet_from key 1) (Const(n2w 8));
panLang.Shift ast.Lsl (octet_from key 2) (Const(n2w 16));
panLang.Shift ast.Lsl (octet_from key 3) (Const(n2w 24))].
Fixpoint source_site (select:prog 64->option(exp 64)) p :=
match select p with Some e=>Some e|None=>
match p with Seq a b|If _ a b=>match source_site select a with Some x=>Some x|None=>source_site select b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>source_site select q|_=>None end end.
Definition assigned_value (key:decname) (p:prog 64) :=
match p with Assign Local k e|Dec k _ e _=>if bool_decide (k=key) then Some e else None|_=>None end.












Definition input_window {F} (s:state 64 F) base input start count :=
forall k,k<count -> mem_load_byte (memory s) (memaddrs s) (be s) (base+n2w k)%w=
Some(nthN (start+k) input (n2w 0)).
Lemma eval_offset {F} (s:state 64 F) key base input start :
has_word s key base -> input_window s base input start 4 ->
eval s (offset_expression key)=Some(ValWord(n2w(le32 input start))).
Proof.
intros P Bytes;assert (Get:forall k,k<4 -> eval s (octet_from key k)=Some(ValWord(n2w(byte input (start+k))))).
{ intros k K;unfold octet_from;destruct (N.eqb_spec k 0) as [->|NZ].
- cbn [eval];rewrite P;cbn [ValWord];pose proof (Bytes 0 K) as B;rewrite (proj1 WORD_ADD_0) in B;rewrite B;reflexivity.
- remember (Op Add [Var Local key;Const(n2w k)]:exp 64) as a.
assert (A:eval s a=Some(ValWord(base+n2w k)%w)) by (subst a;apply increment_eval,P).
cbn [eval];rewrite A;cbn [ValWord];rewrite Bytes by exact K;reflexivity. }
unfold offset_expression;apply (eval_word_op _ _ _ (four_values input start));[|cbn [wordLang.word_op];rewrite four_pack;reflexivity].
cbn [four_values word_operands];repeat split.
all: try (pose proof (Get 0 ltac:(lia)) as Zero;rewrite N.add_0_r in Zero;exact Zero).
all: apply eval_shift;[lia|apply Get;lia].
Qed.

Lemma input_subwindow {F} (s:state 64 F) base input start count offset n :
input_window s base input start count -> offset+n<=count ->
input_window s (base+n2w offset)%w input (start+offset) n.
Proof. intros All Fit k K;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-N.add_assoc;apply All;lia. Qed.
Definition request_start input:=2+le32 input 2.
Lemma payload_start_eq input : payload_start input=request_start input+le32 input (request_start input).
Proof. reflexivity. Qed.
End Qz1f1.

Module Qz1f2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.

Import list.
Import Qz8c.
Import Qz1f0.
Import rich_list.
Import HostMemory ByteCodec.
Import BitmapImageFacts SourceMemoryInstallation.
Import Qz1f1.
Lemma zero_padding n k : nthN k (REPLICATE n (n2w 0:word8)) (n2w 0)=n2w 0.
Proof. rewrite nthN_eq_nth;generalize (N.to_nat k);induction n using N.peano_ind;intros [|j];rewrite ?(proj1 (REPLICATE_thm _ _)),?(proj2 (REPLICATE_thm _ _));cbn;auto.
Qed.
Lemma host_input_index input k : nthN (16+k) (hostInputBytes input) (n2w 0)=nthN k input (n2w 0).
Proof.
unfold hostInputBytes.
assert (Z:LENGTH (REPLICATE 8 (n2w 0:word8))=8) by reflexivity.
assert (L:LENGTH (leBytes(n2w(LENGTH input)))=8) by reflexivity.
rewrite nthN_append_right by (rewrite Z;lia);rewrite Z.
rewrite nthN_append_right by (rewrite L;lia);rewrite L.
replace (16+k-8-8) with k by lia.
destruct (N.lt_ge_cases k (LENGTH input)) as [Inside|Beyond].
- apply nthN_append_left,Inside.
- rewrite nthN_append_right by exact Beyond;rewrite zero_padding,nthN_eq_nth;symmetry;apply nth_overflow;rewrite LENGTH_length in Beyond;lia.
Qed.

Lemma host_input_byte_at input k : inputStart+16+k<inputEnd ->
guestHostMemory input (n2w(inputStart+16+k))=Some(nthN k input (n2w 0)).
Proof.
intro Bound;unfold guestHostMemory;rewrite w2n_n2w,N.mod_small by (unfold inputEnd,inputSize,inputStart in *;change (1073741824+16+k<18446744073709551616);lia).
assert (Inside:((inputStart<=?inputStart+16+k) && (inputStart+16+k<?inputEnd))%bool=true) by (apply Bool.andb_true_iff;split;[apply N.leb_le|apply N.ltb_lt];lia).
rewrite Inside;replace (inputStart+16+k-inputStart) with (16+k) by lia;rewrite host_input_index;reflexivity.
Qed.
Definition host_copy {F} (s:state 64 F) base input bytes :=
forall k,k<bytes -> mem_load_byte (memory s) (memaddrs s) (be s) (base+n2w k)%w=
guestHostMemory input (n2w(inputStart+16+k)).



Definition host_octets input k offsets := List.map (fun j=>nthN (k+j) input (n2w 0:word8)) offsets.
Lemma read_input_offsets input k offsets :
List.Forall (fun j=>inputStart+16+k+j<inputEnd) offsets ->
readHost (guestHostMemory input)
(List.map (fun j=>(n2w(inputStart+16+k)+n2w j:word 64)%w) offsets)=Some(host_octets input k offsets).
Proof.
intro In;induction In as [|j offsets Bound _ IH];[reflexivity|].
cbn [List.map readHost host_octets] in *;rewrite word_add_n2w.
replace (inputStart+16+k+j) with (inputStart+16+(k+j)) by lia.
rewrite host_input_byte_at by lia;rewrite IH;reflexivity.
Qed.
Theorem shared_input_word input k configuration bytes :
sharedWidth configuration=8 -> wordOfLeBytes bytes=n2w(inputStart+16+k) ->
LENGTH bytes=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead (guestHostMemory input) configuration bytes=
ffi.Oracle_return (guestHostMemory input) (host_octets input k (COUNT_LIST 8)).
Proof.
intros Width Address Size Room;unfold sharedOracle;rewrite Width,Address,Size.
rewrite read_input_offsets.
- change (REPLICATE (8-8) (n2w 0:word8)) with ([]:list word8);rewrite app_nil_r;reflexivity.
- change (List.Forall (fun j=>inputStart+16+k+j<inputEnd) [0;1;2;3;4;5;6;7]);repeat constructor;lia.
Qed.
End Qz1f2.

Module Qz1f3.
Import Base.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import ByteCodec HostMemory.
Import Parameters SourceSemantics.
Import panLang.
Import panSem.
Import Classical.
Import Qz1f2.
Open Scope N_scope.

Lemma encoded_address_roundtrip (addr : word 64) :
wordOfLeBytes (word_to_bytes addr false) = addr.
Proof.
change (word_to_bytes addr false) with
(List.map (fun i=>get_byte (n2w i) addr false) [0;1;2;3;4;5;6;7]).
cbn [List.map].
unfold wordOfLeBytes; cbn [fold_right];unfold get_byte,w2w;
rewrite !w2n_n2w,!w2n_lsr.
change (dimword 8) with 256.
repeat match goal with
| |- context [2 ^ byte_index ?j false] =>
let d:=eval vm_compute in (2 ^ byte_index j false) in
change (2 ^ byte_index j false) with d
end.
transitivity (n2w (w2n addr):word 64);[f_equal|apply n2w_w2n].
set (x:=w2n addr).
assert (bound:x<18446744073709551616) by exact (w2n_lt addr).
assert (digits:forall i, x/(256^i) = 256*(x/(256^(i+1)))+(x/(256^i)) mod 256).
{ intro i;rewrite N.pow_add_r,N.pow_1_r, <- N.Div0.div_div.
apply N.div_mod;discriminate. }
assert (top:x/18446744073709551616=0) by (apply N.div_small;exact bound).
Ltac digit x digits top i :=
let D:=fresh "D" in pose proof (digits i) as D;
let lo:=eval vm_compute in (256^i) in
let hi:=eval vm_compute in (256^(i+1)) in
change (x/lo=256*(x/hi)+(x/lo) mod 256) in D;
rewrite (N.mul_comm 256) in D;try rewrite top in D;rewrite <-D.
let step i := digit x digits top i in
step 7;step 6;step 5;step 4;step 3;step 2;step 1;step 0.
now rewrite N.div_1_r.
Qed.

Corollary serialized_shared_input_word input k configuration :
sharedWidth configuration=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead (guestHostMemory input) configuration
(word_to_bytes (n2w(inputStart+16+k):word 64) false)=
ffi.Oracle_return (guestHostMemory input) (host_octets input k (COUNT_LIST 8)).
Proof.
intros Width Room;apply shared_input_word;try assumption.
- apply encoded_address_roundtrip.
- reflexivity.
Qed.

(** The shared load in the input-copy loop reads a complete word. Earlier
    reads may already have appended events to the source trace. *)
Theorem input_word_load input k vk v (s : state 64 HostMemory) :
let addr := (n2w(inputStart+16+k):word 64) in
let bytes := host_octets input k (COUNT_LIST 8) in
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s addr -> inputStart+16+k+8<=inputEnd ->
exists t, sh_mem_load vk v addr 0 s=(None,t) /\
t=set_ffi (mk_ffi_state sourceOracle (guestHostMemory input)
(io_events (panSem.ffi s)++[IO_event (SharedMem MappedRead) [n2w 0]
(ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk v (ValWord(word_of_bytes false (n2w 0) bytes)) s).
Proof.
intros addr bytes Oracle Host Mapped Room;unfold sh_mem_load;cbn [N.eqb].
destruct (classical_dec _) as [|Bad];[|contradiction].
unfold call_FFI;rewrite Oracle,Host;cbn [sourceOracle].
pose proof (serialized_shared_input_word input k [n2w 0] eq_refl Room) as Read.
fold addr in Read;rewrite Read.
match goal with |- context [negb ?b] => replace b with false by reflexivity end.
change (LENGTH (host_octets input k (COUNT_LIST 8))) with 8.
change (LENGTH (word_to_bytes addr false)) with 8.
eexists;split;reflexivity.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import asm.
Import Qze Qz1c Qz1 Qz50.

Lemma input_copy_iteration input k base old (s t:state 64 HostMemory) :
has_word s (strlit "i") (n2w k) -> has_word s (strlit "p") base ->
has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s (n2w(inputStart+16+k)) -> inputStart+16+k+8<=inputEnd ->
evaluate(copy_step,s)=(None,t) ->
let dst := (base+n2w k)%w in
memory t dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))) /\
(forall other, other<>dst -> memory t other=memory s other) /\
memaddrs t dst /\ ffi_state_ffi_state (panSem.ffi t)=guestHostMemory input /\
locals t=(locals s |+ (strlit "w",ValWord(word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8)))) |+ (strlit "i",ValWord(n2w(k+8)))).
Proof.
intros Idx Base Old Oracle Host Mapped Room Run dst.
destruct (seq_done _ _ _ _ Run) as (s1 & SharedRead & Rest).
destruct (seq_done _ _ _ _ Rest) as (s2 & Store & Next).
destruct (input_word_load input k Local (strlit "w") s Oracle Host Mapped Room)
as (loaded & Read & Structure).
rewrite evaluate_eqn in SharedRead;cbn [evaluate_body eval extra.OPT_MMAP lookup_kvar] in SharedRead.
rewrite Idx,Old in SharedRead.
change (sh_mem_load Local (strlit "w") (n2w 1073741840+(n2w k+n2w 0))%w 0 s=(None,s1)) in SharedRead.
rewrite (proj1 WORD_ADD_0),word_add_n2w in SharedRead.
change (sh_mem_load Local (strlit "w") (n2w(inputStart+16+k)) 0 s=(None,s1)) in SharedRead.
rewrite Read in SharedRead;apply (f_equal snd) in SharedRead;cbn [snd] in SharedRead;subst s1.

assert (D:eval loaded (Op Add [Var Local (strlit "p");Var Local (strlit "i")])=Some(ValWord dst)).
{ rewrite Structure;cbn [eval extra.OPT_MMAP set_ffi set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite Base,Idx;unfold dst;change (Some(ValWord(base+(n2w k+n2w 0))%w)=Some(ValWord(base+n2w k)%w)).
rewrite (proj1 WORD_ADD_0);reflexivity. }
assert (V:eval loaded (Var Local (strlit "w"))=Some(ValWord(word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))))).
{ rewrite Structure;cbn [eval set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct (stored_word _ _ _ _ _ _ D V Store) as (Dom & Written & Other).
assert (StoreState:exists m,s2=set_memory m loaded).
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite D,V in Store;cbn [ValWord] in Store.
match type of Store with context [mem_stores ?a ?b ?c ?d]=>destruct (mem_stores a b c d) end;[injection Store as <-;eauto|discriminate Store]. }
destruct StoreState as (m & ->).
assert (Index:has_word (set_memory m loaded) (strlit "i") (n2w k)).
{ rewrite Structure;unfold has_word;cbn [set_memory set_ffi set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;exact Idx. }
pose proof (increment_eval _ _ _ (n2w 8) Index) as Inc.
rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next.
unfold increment in Inc;rewrite Inc,word_add_n2w in Next;destruct (is_valid_value _ _ _ _);[|discriminate Next].
injection Next as <-;split;[exact Written|]. split;[rewrite Structure in Other;exact Other|].
split;[exact Dom|]. rewrite Structure;split;reflexivity.
Qed.
End Qz1f3.

Module Qz1f4.
Import Base Classical.
Import words byte alignment.
Import lemmas.
Import list rich_list.
Import GasLimit HostMemory.
Import Parameters.
Import panSem.
Import Qz1f2 Qz1f1 Qz1.
Import string.
Import mlstring.
Import Qz1f0.
Open Scope N_scope.

Lemma input_octet_lane input k j : j<8 ->
get_byte (n2w j) (word_of_bytes false (n2w 0:word 64)
(host_octets input k (COUNT_LIST 8))) false = nthN (k+j) input (n2w 0).
Proof.
intro J;rewrite get_byte_word_of_bytes_le by (change (8<=64 /\ j<8);lia).
assert (cases:j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6 \/ j=7) by lia.
repeat destruct cases as [->|cases];try subst j;reflexivity.
Qed.

Theorem copied_word_byte {F} (s:state 64 F) input k (dst:word 64) j :
aligned 3 dst=true -> memaddrs s dst -> be s=false -> j<8 ->
memory s dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))) ->
mem_load_byte (memory s) (memaddrs s) (be s) (dst+n2w j)%w=
Some(nthN (k+j) input (n2w 0)).
Proof.
intros Aligned Mapped Endian J Stored.
assert (Small:w2n (n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;change (j<18446744073709551616);lia).
assert (Base:byte_align (dst+n2w j)%w=dst).
{ apply (align_add_aligned 3);rewrite Small;auto. }
unfold mem_load_byte;rewrite Base,Stored,Endian.
destruct (classical_dec _) as [|Bad];[|contradiction].
rewrite <- (input_octet_lane input k j J);f_equal;unfold get_byte;f_equal;f_equal.
unfold byte_index,word_add;rewrite w2n_n2w,Small;change (8*((w2n dst+j) mod 18446744073709551616 mod 8)=8*(j mod 8)).
apply aligned_iff in Aligned;change (w2n dst mod 8=0) in Aligned.
pose proof (w2n_lt dst) as Bound;change (w2n dst<18446744073709551616) in Bound.
assert (Room:w2n dst+j<18446744073709551616) by lia.
rewrite (N.mod_small _ _ Room),N.Div0.add_mod,Aligned,N.add_0_l,N.Div0.mod_mod;reflexivity.
Qed.

Definition copied_input_words {F} (s:state 64 F) base input bytes :=
forall k, k mod 8=0 -> k<bytes ->
let dst:=(base+n2w k)%w in
aligned 3 dst=true /\ memaddrs s dst /\
memory s dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))).

Lemma copied_words_cover_input {F} (s:state 64 F) base input bytes :
copied_input_words s base input bytes -> be s=false ->
inputStart+16+bytes<=inputEnd -> host_copy s base input bytes.
Proof.
intros Words Endian Room i Inside.
set (k:=i/8*8);set (j:=i mod 8).
assert (Split:i=k+j) by (unfold k,j;pose proof (N.div_mod i 8 ltac:(discriminate));lia).
assert (Lane:j<8) by (apply N.mod_lt;discriminate).
destruct (Words k ltac:(unfold k;apply N.Div0.mod_mul) ltac:(lia)) as (Aligned & Mapped & Stored).
pose proof (copied_word_byte s input k (base+n2w k)%w j Aligned Mapped Endian Lane Stored) as Byte.
rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-Split in Byte.
rewrite Byte,host_input_byte_at by lia;reflexivity.
Qed.
End Qz1f4.

Module Qz1f5.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz26 Qze Qz1 Qz1f3 Qz1f4 Qz1f2 Qz68 Qz1f0 Qz1f1.
Open Scope N_scope.

Definition copy_guard : exp 64 := Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "len")).
Lemma copy_guard_test {F} (s:state 64 F) k len :
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
k<dimword 64 -> len<dimword 64 ->
eval s copy_guard=Some(ValWord(if k<?len then n2w 1 else n2w 0)).
Proof.
intros I L K N;unfold copy_guard;cbn [eval];rewrite I,L;cbn [ValWord word_cmp].
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by assumption;reflexivity.
Qed.

Lemma copy_step_no_break {F} (s t:state 64 F) : evaluate(copy_step,s)<>(Some panSem.Break,t).
Proof.
unfold copy_step,copy_tail,blob,Qz3.function_body;cbn [Ast.guestFn_input_blob body].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
match goal with |- context [evaluate (?p,s)]=>rewrite (evaluate_eqn p s) end.
cbn [evaluate_body];unfold sh_mem_load;cbn [nb_op N.eqb].
destruct (eval s _) as [[[addr]| | ]|];try discriminate.
destruct (lookup_kvar _ _ _) as [[[w]| | ]|];try discriminate.
destruct (classical_dec _);try discriminate;destruct (call_FFI _ _ _ _);try discriminate.
apply Qz26.break_free_sound;reflexivity.
Qed.

Lemma extend_copy input base k (s t:state 64 HostMemory) :
k mod 8=0 -> k+8<dimword 64 ->
aligned 3 (base+n2w k)%w=true -> memaddrs t=memaddrs s ->
copied_input_words s base input k ->
memory t (base+n2w k)%w=Word(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8))) ->
(forall other,other<>(base+n2w k)%w -> memory t other=memory s other) ->
memaddrs t (base+n2w k)%w -> copied_input_words t base input (k+8).
Proof.
intros K Size A Dom Prev Written Other Valid j Al LT.
destruct (N.eq_dec j k) as [->|Diff];[repeat split;assumption|].
assert (Before:j<k) by lia.
destruct (Prev j Al Before) as (Align & In & Word).
split;[exact Align|]. split;[rewrite Dom;exact In|].
rewrite Other;[exact Word|]. intro Eq;apply Diff,(proj1 (offset_equal base j k ltac:(lia) ltac:(lia)));exact Eq.
Qed.

Theorem completed_copy_state input base len (s t:state 64 HostMemory) :
aligned 3 base=true -> inputStart+16+len<=inputEnd ->
forall k old, k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> copied_input_words s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
has_word t (strlit "p") base /\ has_word t (strlit "len") (n2w len) /\ copied_input_words t base input len.
Proof.
intros Align Cap;change (1073741840+len<=1207959552) in Cap;revert s t.
enough (Loop:forall rem k, rem=len+7-k -> forall (s t:state 64 HostMemory) old,
k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> copied_input_words s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) -> has_word t (strlit "p") base /\ has_word t (strlit "len") (n2w len) /\ copied_input_words t base input len)
by (intros s t k old;exact (Loop _ k eq_refl s t old)).
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Prev Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Small:k+8<dimword 64) by (change (k+8<18446744073709551616);lia).
rewrite (copy_guard_test s k len I L ltac:(lia) ltac:(change (len<18446744073709551616);lia)) in Run.
destruct (N.ltb_spec k len) as [More|Done].
2:{ change (negb (bool_decide (n2w 0=(n2w 0:word 64)))) with false in Run.
injection Run as <-;split;[exact P|split;[exact L|]];intros j Al J;apply Prev;[assumption|lia]. }
change (negb (bool_decide (n2w 1=(n2w 0:word 64)))) with true in Run.
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(copy_step,dec_clock s)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact (copy_step_no_break _ _ Step).
+ exfalso;pose proof (counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock s) _ I) as Post.
rewrite Step in Post;exact Post.
- assert (Room:inputStart+16+k+8<=inputEnd) by (change (1073741840+k+8<=1207959552);lia).
assert (Mapped:sh_memaddrs s (n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change ((1073741840+k) mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change (1073741824<=1073741840+k<1207959552) ||
change (1073741840+k<18446744073709551616);lia. }
destruct (input_copy_iteration input k base old (dec_clock s) mid I P W Oracle Host Mapped Room Step)
as (Written & Others & Valid & Host' & Loc).
destruct (evaluate_invariants _ _ _ _ Step) as (Dom & Sh & _ & _ & _ & _ & _ & Oracle').
eapply (IH (len+7-(k+8)) ltac:(lia) (k+8) eq_refl mid t
(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ eapply (extend_copy input base k (dec_clock s) mid);try eassumption.
apply (proj1 (aligned_add_sub_cor 3 base (n2w k) (conj Align (MOD_0_aligned k 3 K)))).
+ exact Run.
Qed.
End Qz1f5.

Module Qz1f6.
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
Import Qz1ef Qz1f5 Qze Qz1f4 Qz1 Qz4d Qz8f Qzdf Qz73 Qz4f Qz3 Qz5 Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c.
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
End Qz1f6.

Module Qz1f7.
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
Import Qz1f6 Qz1ef Qz1f5 Qze Qz1f4 Qz1 Qz4d Qz8f Qzdf Qz73 Qz4f Qz3 Qz5 Qz67.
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

Import Qz1f2 Qz1f1.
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
End Qz1f7.

Module Qz1f8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qz7 Qz1 Qz3 Qze Qz80 Qz167 Qz107 Qzcb Qzc Qz18 Qz5 Qzb.
Open Scope N_scope.
Lemma oversized_guard_runs_trap {F} (s:state 64 F) w:
has_word s (strlit "len") w -> 1073741808<w2n w ->
evaluate(length_guard,s)=evaluate(discard "trap_with" [panLang.Const(n2w 8)],s).
Proof.
intros L Big. change length_guard with (If (Cmp Lower (panLang.Const (n2w 1073741808)) (Var Local (strlit "len"))) (discard "trap_with" [panLang.Const (n2w 8)]) panLang.Skip).
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite L;cbn [ValWord word_cmp].
rewrite word_lo_w2n. change (w2n(n2w 1073741808:word 64)) with 1073741808.
apply N.ltb_lt in Big;rewrite Big;reflexivity.
Qed.
Definition oversized_guard_price:=match normal_quote trap_price_env length_guard with Some n=>n|None=>0 end.
Example oversized_guard_checked:normal_quote trap_price_env length_guard=Some oversized_guard_price.
Proof. vm_compute;reflexivity. Qed.
Theorem oversized_suffix_work {F} (s:state 64 F) w:
mapped s -> has_word s (strlit "len") w -> 1073741808<w2n w ->
work_at s (Seq length_guard blob_alloc) (1+(oversized_guard_price+0)).
Proof.
intros M L Big. apply seq_after_work.
- intros r t k;exact(normal_quote_sound _ trap_price_sound _ _ oversized_guard_checked s r t k M).
- intros u E;rewrite(oversized_guard_runs_trap s w L Big) in E.
exact(False_rect _ (trap_stops s u _ (proj1 M) E)).
Qed.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz1f7 Qz1ef Qzb5 Qzc7 Qz12f.
Definition blob_length_read:=ShMemLoad OpW Local (strlit "len") (panLang.Const(n2w(inputStart+8))):prog 64.
Definition oversized_blob_price:=2+(1+(statement_steps blob_length_read+(1+oversized_guard_price))).
Theorem oversized_input_blob_work input (s:state 64 HostMemory):
mapped s -> ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input -> sh_memaddrs s=sharedDomain ->
1073741808<guest_input_length input -> work_at s blob oversized_blob_price.
Proof.
intros M Oracle Host Domain Big r t k Run Good Work.
change blob with (Dec (strlit "len") One (panLang.Const(n2w 0))
(Seq blob_length_read (Seq length_guard blob_alloc))) in Run,Work.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v [= <-] u o h E Nt W.
lazymatch type of E with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(seq_after_work start blob_length_read _ (statement_steps blob_length_read) (1+oversized_guard_price) _ _ o u h E Nt W).
- intros res last j;apply(normal_quote_sound no_prices empty_prices_sound);[reflexivity|exact M].
- intros mid R.
assert(D:sh_memaddrs start(n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
unfold blob_length_read in R;rewrite evaluate_eqn in R;cbn [evaluate_body eval lookup_kvar] in R.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in R;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,mid)) in R;rewrite Read in R;injection R as <-.
rewrite <- (N.add_0_r oversized_guard_price);eapply oversized_suffix_work;[exact M| |exact Big].
unfold has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1f8.

Module Qz1f9.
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
Import Qz3 Qz5 Qz193 Qz18 Qz7f Qzc Qzb Qz11 Qz80 Qzcd Qzb5 Qzcb Qz10.
Open Scope N_scope.
Section Quote.
Variable site:prog 64->option N.
Fixpoint call_site_quote (callee:mlstring->option N) (p:prog 64) : option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (call_site_quote callee a) (call_site_quote callee b))
|If g a b=>prefix_grade (statement_steps p) (both_cost N.max (call_site_quote callee a) (call_site_quote callee b))
|Dec _ _ e q=>prefix_grade (1+operand_steps e) (call_site_quote callee q)
|DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (callee f) (call_site_quote callee q))
|_=>match site p with Some n=>Some n|None=>normal_quote callee p end end.
Theorem call_site_quote_sound {F} (site_sound:forall p n,site p=Some n -> @fine_budget F statement_steps p n) callee : @normal_env F callee -> forall p n,call_site_quote callee p=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn [call_site_quote] in Q.
all:try solve [first [eapply (normal_quote_sound _ Env);exact Q|
lazymatch type of Q with context [match site ?p with _=>_ end] =>
destruct (site p) eqn:Lit;[injection Q as <-;apply site_sound,Lit|eapply (normal_quote_sound _ Env);exact Q] end]].
- destruct (call_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact (IH _ _ B (set_var m v st) o u h M).
- destruct (call_site_quote callee p1) as [a|] eqn:A,(call_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (sequence_work_at _ _ a b st M (fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct (call_site_quote callee p1) as [a|] eqn:A,(call_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [[[w]| | ]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
lazymatch type of E with evaluate(?q,st)=_=>destruct (source_work_total statement_steps q st) as [h H];rewrite H in W end;
first [pose proof (IH _ _ A st r t h M E Nt H)|pose proof (IH _ _ B st r t h M E Nt H)];injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(call_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (declaration_call_work_at _ _ _ _ _ a b st (fun _=>True) M).
+ intros ps body ret ls L;split;[intros o u h;exact (Env _ _ _ _ _ L A (set_locals ls (dec_clock st)) o u h M)|auto].
+ intros u ls Mu _ o z h;exact (IH _ _ B (set_locals ls u) o z h Mu).
Qed.

End Quote.
End Qz1f9.

Module Qz1fa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qz7 Qz1 Qz3 Qze Qz80 Qz167 Qz107 Qzcb Qzc Qz18 Qz5 Qzb.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz1f7 Qz1ef Qzb5 Qzc7 Qz12f.
Import panProps.
Import Qz1f8 Qz4d Qz67 Qz8f Qz147 Qzcd Qzd.
Local Opaque evaluate guest_table.
Import Qz1f6 Qzf Qz7f Qz1f5 Qz10 Qz2 Qzc Qz11.
Import Qz1d0.
Definition ssz_read_prices:=add_normal (add_normal (add_normal FEMPTY (strlit "ssz_fail")) (strlit "host_input_byte")) (strlit "host_input_le32").
Lemma ssz_read_env {F}:@normal_env F (normal_lookup ssz_read_prices).
Proof. unfold ssz_read_prices;repeat apply add_normal_sound;exact normal_seed_sound. Qed.
Definition offset_quotes:=(normal_quote (normal_lookup ssz_read_prices) offset_prefix,
normal_quote (normal_lookup ssz_read_prices) offset_step,normal_quote (normal_lookup ssz_read_prices) offset_end).
Example offset_quotes_checked:offset_quotes=(Some 6,Some 52,Some 15).
Proof. vm_compute;reflexivity. Qed.
Definition ssz_offset_price w:=1+(6+(2+(1+((4+56*log_visits w)+15)))).
Theorem ssz_offsets_work {F} (s:state 64 F) w:
mapped s ->has_word s(strlit "n")w ->Qzcb.work_at s offsets (ssz_offset_price w).
Proof.
intros M Len;unfold ssz_offset_price;change offsets with (Seq offset_prefix (Dec (strlit "i") One (panLang.Const (n2w 0))
(Seq (While (Cmp Less (Var Local(strlit "i")) (Var Local(strlit "n"))) offset_step) offset_end))).
apply seq_after_work.
- intros r t k;exact(normal_quote_sound _ ssz_read_env _ _ (f_equal (fun x=>fst(fst x)) offset_quotes_checked) s r t k M).
- intros u R;pose proof(counter_effect_sound (strlit "n") offset_prefix 0 eq_refl s w Len) as Lu;rewrite R,(proj1 WORD_ADD_0) in Lu.
pose proof(mapped_preserved _ _ _ _ R M) as Mu;intros r t k E Nt W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros i [= <-] last o j Next Good J.
lazymatch type of Next with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(sequence_work_at _ offset_end (4+56*log_visits w) 15 start Mu _ _ o last j Next Good J).
+ apply(signed_variable_loop start (strlit "i") (strlit "n") offset_step w 52 eq_refl eq_refl eq_refl
(@normal_quote_sound F _ ssz_read_env _ _ (f_equal (fun x=>snd(fst x)) offset_quotes_checked)) Mu).
* unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu.
* unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ exact(@normal_quote_sound F _ ssz_read_env _ _ (f_equal snd offset_quotes_checked)).
Qed.
Lemma literal_offset_work {F} (s:state 64 F) off fixed len w:
mapped s -> let site:=discard "ssz_check_offsets" [off;panLang.Const w;fixed;len] in
Qzcb.work_at s site (statement_steps site+ssz_offset_price w).
Proof.
intro M;apply discard_call_work;intros vs p ls sh A L.
cbn [extra.OPT_MMAP eval] in A;destruct(eval s off) as [a|];[|discriminate A];
destruct(eval s fixed) as [b|];[|discriminate A];destruct(eval s len) as [c|];[|discriminate A];injection A as <-.
unfold lookup_code in L;rewrite (proj1 M),offsets_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
apply ssz_offsets_work;[exact M|reflexivity].
Qed.

Import Qz1f9.
Definition literal_offset_site (p:prog 64):option N:=
match p with
| panLang.Call (Some(None,None)) f [off;panLang.Const w;fixed;len]=>
if bool_decide(f=strlit "ssz_check_offsets") then Some(statement_steps p+ssz_offset_price w) else None
| _=>None end.
Lemma literal_offset_site_sound {F} p n:literal_offset_site p=Some n -> @fine_budget F statement_steps p n.
Proof.
destruct p;try discriminate;destruct o as [[[dst|] [h|]]|];try discriminate.
destruct l as [|a [|b [|c [|d [|e tl]]]]];try (destruct b);try discriminate.
all:cbn [literal_offset_site];destruct (bool_decide _) eqn:B;try discriminate;apply bool_decide_spec in B;subst.
intros [= <-] s r t k M;exact(literal_offset_work s _ _ _ _ M r t k).
Qed.
Definition header_quote:=call_site_quote literal_offset_site (normal_lookup ssz_read_prices) (function_body guestFn_precheck_host_ssz_header).
Example header_quote_value:header_quote=Some 1823.
Proof. vm_compute;reflexivity. Qed.
Theorem ssz_header_work {F}:@fine_budget F statement_steps (function_body guestFn_precheck_host_ssz_header) 1823.
Proof. exact(call_site_quote_sound literal_offset_site (@literal_offset_site_sound F) _ ssz_read_env _ _ header_quote_value). Qed.
End Qz1fa.

Module Qz1fb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qz7 Qz1 Qz3 Qze Qz80 Qz167 Qz107 Qzcb Qzc Qz18 Qz5 Qzb.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz1f7 Qz1ef Qzb5 Qzc7 Qz12f.
Import panProps.
Import Qz1f8 Qz4d Qz67 Qz8f Qz147 Qzcd Qzd.
Local Opaque evaluate guest_table.
Import Qz1f6 Qzf Qz7f Qz1f5 Qz10 Qz2 Qzc Qz11.
Definition mapped_copy_iterations:=1+copy_limit/8.
Definition mapped_copy_loop_price:=4+19*mapped_copy_iterations.
Definition copy_rank {F} (s:state 64 F) n:=exists units,
has_word s(strlit "i")(n2w(8*units)) /\ units<=copy_limit/8 /\
n=mapped_copy_iterations-units /\ mapped s /\ sh_memaddrs s=sharedDomain.
Lemma mapped_copy_loop_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->has_word s(strlit "i")(n2w 0) ->
Qzcb.work_at s (While copy_guard copy_step) mapped_copy_loop_price.
Proof.
intros M Dom I r t k E Good W.
refine(ranked_fine_work statement_steps copy_guard copy_step copy_rank 15 _ mapped_copy_iterations s r t _ E Good k W).
- intros st n v res u (units & Index & Bound & -> & Map & Sh) G Nz Clock Run Nt;split.
+ intros h;exact(normal_quote_sound no_prices empty_prices_sound copy_step 15 eq_refl (dec_clock st) res u h Map Run Nt).
+ unfold mapped_copy_iterations.
destruct res as [res|];[destruct res|];try lia.
* exfalso;pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock st) _ Index) as Next;rewrite Run in Next;exact Next.
* assert(NotEdge:units<>copy_limit/8).
{ intros ->;exact(copy_at_edge_fails (dec_clock st) u Sh Index Run). }
exists(1+copy_limit/8-(units+1));split;[lia|exists(units+1);repeat split].
-- pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock st) _ Index) as Next.
rewrite Run,word_add_n2w in Next;replace (8*(units+1)) with (8*units+8) by lia;exact Next.
-- lia.
-- exact(proj1(mapped_preserved _ _ _ _ Run Map)).
-- exact(proj2(mapped_preserved _ _ _ _ Run Map)).
-- destruct(evaluate_invariants _ _ _ _ Run) as (_ & Keep & _);exact(eq_trans Keep Sh).
- exists 0;split;[exact I|split;[apply N.le_0_l|split;[lia|auto]]].
Qed.

Definition mapped_copy_tail_price:=2+(2+(1+(mapped_copy_loop_price+statement_steps copy_ret))).
Lemma mapped_copy_tail_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qzcb.work_at s copy_tail mapped_copy_tail_price.
Proof.
intros M D r t k E Nt W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros i [= <-] u o h Ei Ni Wi.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ Ei Ni Wi);intros w [= <-] z res j Ew Nw Ww.
lazymatch type of Ew with evaluate(_,?st)=_=>set(start:=st) in * end.
apply (sequence_work_at (While copy_guard copy_step) copy_ret mapped_copy_loop_price (statement_steps copy_ret) start M) with (r:=res)(t:=z);try assumption.
- apply mapped_copy_loop_work;[exact M|exact D|unfold start,has_word;cbn [set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity].
- exact(@normal_quote_sound F no_prices empty_prices_sound copy_ret _ eq_refl).
Qed.
Definition mapped_alloc_price:=statement_steps blob_alloc+(84+mapped_copy_tail_price).
Lemma mapped_blob_alloc_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qzcb.work_at s blob_alloc mapped_alloc_price.
Proof.
intros M D;unfold mapped_alloc_price.
apply declaration_call_work_at with (post:=fun u=>sh_memaddrs u=sharedDomain);[exact M| |].
- intros ps p sh ls Fn;rewrite alloc_lookup_fields in Fn;injection Fn as <- <- <-;split.
+ intros r t k;exact(normal_quote_sound _ trap_price_sound (function_body guestFn_alloc) 84 eq_refl (set_locals ls(dec_clock s)) r t k M).
+ intros v u R;destruct(evaluate_invariants _ _ _ _ R) as (_ & Sh & _);exact(eq_trans Sh D).
- intros u ls Mu Du;exact(mapped_copy_tail_work (set_locals ls u) Mu Du).
Qed.
Definition mapped_blob_price:=2+(1+(statement_steps blob_length_read+(1+(oversized_guard_price+mapped_alloc_price)))).
Theorem mapped_input_blob_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->Qzcb.work_at s blob mapped_blob_price.
Proof.
intros M Dom r t k E Nt W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros w [= <-] u o h R Good J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(seq_after_work start blob_length_read _ (statement_steps blob_length_read) (1+(oversized_guard_price+mapped_alloc_price)) _ _ o u h R Good J).
- intros res last j;exact(normal_quote_sound no_prices empty_prices_sound blob_length_read _ eq_refl start res last j M).
- intros mid Read;destruct(evaluate_invariants _ _ _ _ Read) as (_ & Sh & _).
pose proof(mapped_preserved _ _ _ _ Read M) as Mm;apply seq_after_work.
+ intros res last j;exact(normal_quote_sound _ trap_price_sound _ _ oversized_guard_checked mid res last j Mm).
+ intros z G;destruct(evaluate_invariants _ _ _ _ G) as (_ & Shared & _).
exact(mapped_blob_alloc_work z (mapped_preserved _ _ _ _ G Mm) (eq_trans Shared(eq_trans Sh Dom))).
Qed.
End Qz1fb.

Module Qz1fc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qz7 Qz1 Qz3 Qze Qz80 Qz167 Qz107 Qzcb Qzc Qz18 Qz5 Qzb.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qz1f7 Qz1ef Qzb5 Qzc7 Qz12f.
Import panProps.
Import Qz1f8 Qz4d Qz67 Qz8f Qz147 Qzcd Qzd.
Local Opaque evaluate guest_table.
Definition oversized_host input (s:state 64 HostMemory):=
ffi_state_oracle(panSem.ffi s)=sourceOracle /\ ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input /\
sh_memaddrs s=sharedDomain /\ 1073741808<guest_input_length input.
Definition read_then tail:=Dec (strlit "len") One (panLang.Const(n2w 0)) (Seq blob_length_read tail).
Lemma read_local_header input (s:state 64 HostMemory):
oversized_host input s ->
let start:=set_var (strlit "len") (ValWord(n2w 0)) s in
exists mid,evaluate(blob_length_read,start)=(None,mid) /\
oversized_host input mid /\ has_word mid (strlit "len")(n2w(LENGTH input)) /\ code mid=code s /\ memaddrs mid=memaddrs s.
Proof.
intros (Oracle & Host & Domain & Big) start.
assert(D:sh_memaddrs start(n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
eexists;split.
- unfold blob_length_read;rewrite evaluate_eqn;cbn [evaluate_body eval lookup_kvar].
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z;exact Read.
- repeat split;try assumption;try reflexivity.
Qed.
Definition over_test:exp 64:=Cmp Lower (panLang.Const(n2w 1073741808)) (Var Local(strlit "len")).
Definition pre_guard:=If over_test (panLang.Return(panLang.Const(n2w 0))) panLang.Skip.
Definition pre_tail:=match function_body guestFn_precheck_host_ssz_header with
Dec _ _ _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
Lemma pre_shape:function_body guestFn_precheck_host_ssz_header=read_then (Seq pre_guard pre_tail).
Proof. reflexivity. Qed.
Lemma pre_guard_run {F} (s:state 64 F) w:
has_word s (strlit "len") w ->1073741808<w2n w ->
evaluate(pre_guard,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros L Big;unfold pre_guard,over_test;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite L;cbn [ValWord word_cmp];rewrite word_lo_w2n.
change (w2n(n2w 1073741808:word 64)) with 1073741808;apply N.ltb_lt in Big;rewrite Big;change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s));rewrite evaluate_eqn;reflexivity.
Qed.
Lemma header_return input (s t:state 64 HostMemory) tail v:
oversized_host input s ->evaluate(read_then tail,s)=(Some(panSem.Return v),t) ->
exists mid last,oversized_host input mid /\ has_word mid(strlit "len")(n2w(LENGTH input)) /\ code mid=code s /\
evaluate(tail,mid)=(Some(panSem.Return v),last) /\ t=set_locals(res_var(locals last)(strlit "len",FLOOKUP(locals s)(strlit "len"))) last.
Proof.
intros H E;destruct(read_local_header input s H) as (mid & Read & Hm & L & C & Mem).
destruct(returned_decl _ _ _ _ _ _ _ E) as (z & last & [= <-] & A & ->).
rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite fix_clock_evaluate,Read in A.
exists mid,last;auto.
Qed.
Lemma oversized_pre_return input (s t:state 64 HostMemory) v:
oversized_host input s -> evaluate(function_body guestFn_precheck_host_ssz_header,s)=(Some(panSem.Return v),t) ->
oversized_host input t.
Proof.
rewrite pre_shape;intros H E;destruct(header_return _ _ _ _ _ H E) as (mid & last & Hm & L & C & R & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(pre_guard_run _ _ L (proj2(proj2(proj2 Hm)))) in R;injection R as _ <-;exact Hm.
Qed.
Lemma oversized_no_blob_return input (s t:state 64 HostMemory) v:
mapped s -> oversized_host input s -> evaluate(blob,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change blob with (read_then(Seq length_guard blob_alloc)) in E.
destruct(header_return _ _ _ _ _ H E) as (mid & last & Hm & L & C & R & _).
apply after_trap_guard in R;[|exact(eq_trans C (proj1 M))].
destruct R as [G _];cbn [eval] in G;rewrite L in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G.
pose proof(proj2(proj2(proj2 H))) as Big;apply N.ltb_lt in Big.
change (w2n(n2w 1073741808:word 64)) with 1073741808 in G;unfold guest_input_length in Big;rewrite Big in G;discriminate.
Qed.
Definition pre_guard_price:=match normal_quote no_prices pre_guard with Some n=>n|None=>0 end.
Definition oversized_pre_price:=2+(1+(statement_steps blob_length_read+(1+(pre_guard_price+0)))).
Lemma oversized_pre_work input (s:state 64 HostMemory):
mapped s ->oversized_host input s ->work_at s (function_body guestFn_precheck_host_ssz_header) oversized_pre_price.
Proof.
intros M H r t k E Nt W;rewrite pre_shape in E,W.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W);intros v [= <-] u o h R G J.
lazymatch type of R with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(seq_after_work start blob_length_read _ (statement_steps blob_length_read) (1+(pre_guard_price+0)) _ _ o u h R G J).
- intros res last j;apply(normal_quote_sound no_prices empty_prices_sound);[reflexivity|exact M].
- intros mid A;destruct(read_local_header input s H) as (z & Read & Hm & L & C & Mem).
change (evaluate(blob_length_read,start)=(None,z)) in Read;rewrite A in Read;injection Read as <-.
apply seq_after_work.
+ intros res last j;apply(normal_quote_sound no_prices empty_prices_sound);[reflexivity|split;[rewrite C;exact(proj1 M)|rewrite Mem;exact(proj2 M)]].
+ intros last Run;rewrite(pre_guard_run _ _ L (proj2(proj2(proj2 Hm)))) in Run;discriminate.
Qed.
Import Qz18d Qz10.
Definition pre_call:=discard "precheck_host_ssz_header" [].
Definition host_binding:=match function_body guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
Definition oversized_host_price:=1+((statement_steps pre_call+oversized_pre_price)+(statement_steps host_binding+(oversized_blob_price+0))).
Theorem oversized_decode_host_work input (s:state 64 HostMemory):
mapped s ->oversized_host input s ->Qzcb.work_at s (function_body guestFn_decode_host_input) oversized_host_price.
Proof.
intros M H;change (function_body guestFn_decode_host_input) with (Seq pre_call host_binding).
apply seq_after_work.
- apply discard_call_work;intros vs p ls sh [= <-] L;unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(oversized_pre_work input (set_locals ls (dec_clock s)) M H).
- intros mid A;pose proof(mapped_preserved _ _ _ _ A M) as Mm;destruct(source_work_total statement_steps pre_call s) as (j & J).
destruct(discard_returned_grade s mid _ _ j A J) as (vs & b & ls & sh & v & z & h & [= <-] & L & R & _ & -> & _).
unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
assert(Hm:oversized_host input z) by (exact(oversized_pre_return input (set_locals ls (dec_clock s)) _ _ H R)).
unfold host_binding;apply declaration_call_work_at with (post:=fun _=>False);[exact Mm| |intros u locals Mu []].
intros ps p ret locals D;rewrite input_blob_decl in D;injection D as <- <- <-;split.
+ destruct Hm as (O & Host & Domain & Cap);exact(oversized_input_blob_work input (set_locals locals (dec_clock(set_locals(panSem.locals s)z))) Mm O Host Domain Cap).
+ intros rv u E;exact(oversized_no_blob_return input (set_locals locals (dec_clock(set_locals(panSem.locals s)z))) _ _ Mm Hm E).
Qed.


Lemma discarded_pre_no_return {F} (a b:state 64 F) v:evaluate(pre_call,a)<>(Some(panSem.Return v),b).
Proof.
unfold pre_call,discard;rewrite evaluate_eqn;cbn [evaluate_body extra.OPT_MMAP].
destruct (lookup_code _ _ _) as [[p [ls sh]]|];[|discriminate];destruct(clock a=?0);[discriminate|].
rewrite fix_clock_evaluate;destruct(evaluate(p,_)) as [[res|] u];[destruct res|];try discriminate.
destruct(bool_decide _);discriminate.
Qed.
Lemma oversized_decode_no_return input (s t:state 64 HostMemory) v:
mapped s ->oversized_host input s -> evaluate(function_body guestFn_decode_host_input,s)<>(Some(panSem.Return v),t).
Proof.
intros M H E;change (function_body guestFn_decode_host_input) with (Seq pre_call host_binding) in E.
destruct(seq_return_after pre_call host_binding s t v discarded_pre_no_return E) as (mid & A & Bind).
pose proof(mapped_preserved _ _ _ _ A M) as Mm.
destruct(source_work_total statement_steps pre_call s) as (j & J).
destruct(discard_returned_grade s mid _ _ j A J) as (vs & b & ls & sh & rv & z & h & [= <-] & L & R & _ & -> & _).
unfold lookup_code in L;rewrite (proj1 M),precheck_lookup in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(oversized_pre_return input (set_locals ls(dec_clock s)) z rv H R) as Hz.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (args & p & ls' & sh' & rv' & u & last & [= <-] & L' & R' & _).
unfold lookup_code in L';rewrite (proj1 Mm),input_blob_decl in L';destruct (_ && _)%bool in L';[injection L' as <- _ _|discriminate].
exact(oversized_no_blob_return input (set_locals ls'(dec_clock(set_locals(panSem.locals s)z))) u rv' Mm Hz R').
Qed.
End Qz1fc.

Module Qz1fd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5e Qz38 Qz5d Qz5 Qz3 Qz0.
Import Ast.

Import Qz1ab Qz40 Qz42.
Import Qz1ac.
Fixpoint table_quote m (p:prog 64) : option N := match p with
| Dec _ _ _ q=>table_quote m q
| Seq a b=>both_cost N.add (table_quote m a) (table_quote m b)
| If _ a b=>both_cost N.max (table_quote m a) (table_quote m b)
| DecCall _ _ f _ q=>both_cost (fun b n=>1+b+n) (FLOOKUP m f) (table_quote m q)
| While (Cmp Lower (Var Local key) (RField _ (Var Local name))) b=>
option_map (fun n=>(1+n)*window_budget 16) (table_quote m b)
| _=>nested_quote m p end.
Fixpoint table_checks {F} (p:prog 64) : Prop := match p with
| Dec _ _ _ b | DecCall _ _ _ _ b=>@table_checks F b
| Seq a b | If _ a b=>@table_checks F a /\ @table_checks F b
| While (Cmp Lower (Var Local key) (RField _ (Var Local name))) b=>
framed name b=true /\ nested_stride key b=Some 1 /\ @inside_table F name key b /\ @table_checks F b
| _=>True end.
Local Opaque nested_quote.










Local Opaque tx_prices.
End Qz1fd.

Module Qz1fe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5e Qz38 Qz5d Qz5 Qz3 Qz0.
Import Ast.

Import Qz1ab Qz40 Qz42.
Import Qz1ac Qz1fd.
Definition list_decoder_body fn := match function_body fn with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ b) _)))=>b
| _=>panLang.Skip end.
Lemma authorization_probe {F} : @inside_table F (strlit "lst") (strlit "i") (list_decoder_body guestFn_decode_authorizations).
Proof. intros s t M E.
destruct (head_read_active (list_decoder_body guestFn_decode_authorizations) (table_address (strlit "lst") (strlit "i")) false s t None eq_refl E (or_introl eq_refl)) as [v V].
exact (loaded_inside _ _ _ _ (proj2 M) V). Qed.
Lemma blob_probe {F} : @inside_table F (strlit "lst") (strlit "i") (list_decoder_body guestFn_decode_blob_hashes).
Proof.
intros s t M E;unfold list_decoder_body,function_body in E;cbn [guestFn_decode_blob_hashes body] in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & p & ls & sh & ret & z & u & Args & Look & B & _).
change (extra.OPT_MMAP (eval s) [table_base (strlit "lst");Var Local (strlit "i");Const(n2w 32)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (table_base (strlit "lst"))) as [arr|] eqn:A;[|discriminate Args].
destruct (eval s (Var Local (strlit "i"))) as [idx|] eqn:I;[|discriminate Args].
injection Args as <-;rewrite (proj1 M) in Look.
destruct (fixed_bytes_read arr idx (ValWord(n2w 32)) _ _ _ (dec_clock s) _ _ M Look B) as (a & i & -> & -> & bound).
exists (indexed_word a i 16);split;[apply table_address_at;assumption|exact bound].
Qed.









Local Opaque tx_prices.
End Qz1fe.

Module Qz1ff.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import Qz42 Qz5e.
Import Qz1ab Qz7f Qzc Qz10.
Theorem table_window_fine {F} name key rhs body b :
framed name body=true -> nested_stride key body=Some 1 -> @inside_table F name key body ->
@fine_budget F statement_steps body b ->
let p:=While (Cmp Lower (Var Local key) rhs) body in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+b)*window_budget 16).
Proof.
intros frame step inside price p s r t k M E nt W.
set (rank:=fun st:state 64 F=>1+match eval st (table_address name key) with Some(Val(Word w))=>arena_rank w 16|_=>0 end).
unfold p in *;clear p.
set (g:=Cmp Lower (Var Local key) rhs:exp 64) in *.
assert (cost:k<=statement_steps (While g body)+(statement_steps (While g body)+b)*rank s).
{ eapply (ranked_fine_work statement_steps g body (fun st j=>mapped st /\ j=rank st) b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u [Map ->] G nz clk B good.
destruct (lower_true _ _ _ _ G nz) as (i & up & I & U & L).
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta.
split;[intros h H;exact (price (dec_clock st) _ _ h Map B good H)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia|contradiction].
destruct (inside (dec_clock st) u Map B) as (w & A & valid).
destruct (table_address_parts (dec_clock st) _ _ _ _ I A) as (p & P & ->).
pose proof (table_base_preserved _ _ _ _ _ frame B Logic.I) as same.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite (table_address_at u name key p _ ltac:(now rewrite same) delta),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold window_budget.
destruct(eval s _) as [[[w]| | ]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import string.
Import mlstring.
Import Ast.
Import Qz80 Qz1ac Qz1fe.
Fixpoint descriptor_extra depth (callee:mlstring->option N) (g:exp 64) (b:prog 64):option N:=
match depth with O=>None | S d=>
option_map (fun price=>(statement_steps (While g b)+price)*window_budget 16)
(normal_quote_using (descriptor_extra d callee) callee b) end.
Definition descriptor_quote callee := normal_quote_using (descriptor_extra 2 callee) callee.

Lemma descriptor_loop_checked {F} depth c name key rhs b :
@normal_env F c -> framed name b=true -> nested_stride key b=Some 1 -> @inside_table F name key b ->
@loop_obligations (descriptor_extra depth c) F b ->
@loop_obligations (descriptor_extra (S depth) c) F (While (Cmp Lower (Var Local key) rhs) b).
Proof.
intros Env Fr Nxt Inside Checks n Q;cbn [descriptor_extra] in Q.
destruct(normal_quote_using _ _ _) as [price|] eqn:Quote;[|discriminate Q].
injection Q as <-;apply (table_window_fine name key rhs b price Fr Nxt Inside).
exact(normal_quote_using_sound _ _ Env _ _ Checks Quote).
Qed.

Lemma access_descriptor_budget {F} c : @normal_env F c ->
forall p n, (p=Qz3.function_body guestFn_decode_access_list \/
p=Qz3.function_body guestFn_decode_authorizations \/ p=Qz3.function_body guestFn_decode_blob_hashes) ->
descriptor_quote c p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros Env p n [-> | [-> | ->]] Q;refine (normal_quote_using_sound _ _ Env _ _ _ Q).
all:unfold Qz3.function_body;cbn [guestFn_decode_access_list guestFn_decode_authorizations
guestFn_decode_blob_hashes body loop_obligations].
all:repeat first [exact Logic.I|split|eapply (descriptor_loop_checked _ _ (strlit "lst") (strlit "i"));[exact Env|reflexivity|reflexivity|first [exact access_outer_inside|exact authorization_probe|exact blob_probe]|]
|eapply (descriptor_loop_checked _ _ (strlit "slots") (strlit "j"));[exact Env|reflexivity|reflexivity|exact access_inner_inside|]].
Qed.
End Qz1ff.
