From Candidate Require Import ProofBatch0001 ProofBatch0000.
From Galette Require Base Classical.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words byte alignment bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem.
From Galette.cakeml.compiler.backend Require backend_common stackLang data_to_word wordLang stack_alloc word_to_stack stack_rawcall stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem stackSem stackProps labSem labProps targetSem backendProps wordConvs.
From Galette.cakeml.compiler.backend.proofs Require word_gcFunctions stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof lab_filterProof stack_to_labProof.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler.
From InitE.Guest Require HostMemory.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack RawCalls StackAllocation StackRemoval StackNames.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts stack_swap stack_max clock dec_clock code.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require state_rel gc comp_semantics basic compile_props stack_rel moves inst comp_lemmas syntax comp_correct.
From InitE.Target Require RegisterNameFacts.
From Stdlib Require Setoid ZArith.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.

Module ExactAllocation.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import option pair.
Import combin.
Import words byte alignment.
Import lemmas fcp_defs.
Import bit.
Import pred_set.
Import finite_map alist.

Import misc.
Import ffi.
Import asm.
Import backend_common stackLang data_to_word.


Import stackSem stackProps.
Import stack_alloc.
Import word_gcFunctions.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.
Import stack_allocProof.
Import Qboa.
Section ExactAllocation.
Context {a:N} {cfg_t ffi_t:Type}.
Open Scope fmap_scope.
Variables (compile_rest : cfg_t -> list (N * prog a) -> option (list word8 * cfg_t))
(anything : wordSem.gc_fun_type a) (c : config).
Definition fixed_table (s : stackSem.state a cfg_t ffi_t) :=
(forall k p, lookup k (code s)=Some p -> fixed_program p=true) /\
(forall i k p, MEM (k,p) (FST(SND(compile_oracle s i))) -> fixed_program p=true).
Lemma fixed_table_step (p : prog a) (s s1 : stackSem.state a cfg_t ffi_t) r :
evaluate (p, s) = (r, s1) -> fixed_table s -> fixed_table s1.
Proof.
intros H [H1 H2]. destruct (evaluate_code_bitmaps p s r s1 H) as (k & Eo & Ec & _).
split.
- intros k0 p0 Hl; rewrite Ec in Hl. apply lookup_FOLDL_union_IMP in Hl as [Hl|(t & Ht & Hl)];
[exact (H1 _ _ Hl)|].
apply in_map_iff in Ht as (x & <- & Hx).
apply In_GENLIST_iff in Hx as (i & Hi & ->). cbn in Hl.
rewrite sptree.lookup_fromAList in Hl. apply ALOOKUP_In in Hl.
apply (H2 i k0); unfold is_true; rewrite MEM_In; exact Hl.
- intros n0 k0 p0 Hm; rewrite Eo in Hm; unfold shift_seq in Hm. exact (H2 _ _ _ Hm).
Qed.
Ltac fixed_child := cbn [fst snd STOP]; first [assumption|
match goal with T:fixed_table ?s, L:lookup ?k (code ?s)=Some ?p |- _ =>
let P:=fresh in pose proof (proj1 T k p L) as P; cbn [fixed_program] in P; try apply andb_prop in P as [? ?]; assumption end|
match goal with P:fixed_program _=true |- _=> cbn [fixed_program] in P; apply andb_prop in P as [? ?]; assumption end].
Ltac fixed_state := cbn [fst snd]; repeat match goal with |- fixed_table (dec_clock ?u)=>change (fixed_table u) | |- fixed_table (set_var _ _ ?u)=>change (fixed_table u) end; first [assumption|eapply fixed_table_step; [eassumption|eassumption]].
Ltac rw_reads Hs :=
repeat match goal with
| E : get_var ?v ?s = SOME ?x |- context [get_var ?v (tr compile_rest anything c ?R ?s)] =>
rewrite (get_var_tr compile_rest anything c R s v x E Hs)
| E : get_var_imm ?v ?s = SOME ?x |- context [get_var_imm ?v (tr compile_rest anything c ?R ?s)] =>
rewrite (get_var_imm_tr compile_rest anything c R s v x E Hs)
| E : word_exp ?s ?e = SOME ?x |- context [word_exp (tr compile_rest anything c ?R ?s) ?e] =>
rewrite (word_exp_tr compile_rest anything c R s e x E Hs)
| E : FLOOKUP (regs ?s) ?v = SOME ?x |- context [FLOOKUP ?R ?v] =>
rewrite (FLOOKUP_SUBMAP _ _ _ _ (conj Hs E))
end.

 
Local Theorem SUBMAP_DOMSUB_both {K V : Type} `{EK : EqDecision K} : forall (A B : fmap K V) c0, A ⊑ B -> A \\ c0 ⊑ B \\ c0.
Proof.
intros A B c0 H. apply (proj1 (SUBMAP_DOMSUB_gen A B c0)). eapply SUBMAP_TRANS; split; [apply SUBMAP_DOMSUB|exact H].
Qed.

 
Local Theorem SUBMAP_FUPDATE_both {K V : Type} `{EK : EqDecision K} : forall (A B : fmap K V) n v, A ⊑ B -> A |+ (n, v) ⊑ B |+ (n, v).
Proof. intros A B n v H; apply SUBMAP_mono_FUPDATE, SUBMAP_DOMSUB_both, H. Qed.

Ltac fin_sub Hs :=
cbn [regs set_var set_regs set_store set_store_fld set_fp_var set_memory set_stack set_stack_space
set_ffi set_fp_regs set_code_buffer set_data_buffer set_bitmaps set_clock dec_clock empty_env
unset_var];
repeat (first [exact Hs | apply SUBMAP_FUPDATE_both | apply SUBMAP_REFL | apply SUBMAP_DOMSUB_both
| apply SUBMAP_DRESTRICT_MONOTONE; split; [|intros ? ?; assumption]]).
Ltac fin_len :=
repeat match goal with E : wordSem.buffer_write _ _ _ = SOME _ |- _ =>
apply buffer_write_LBD in E end;
split; [unfold LBD in *; stk_fields; first [assumption | lia]|];
intros Hh; first [exfalso; eapply Hh; reflexivity
| unfold LST in *; stk_fields;
first [ assumption | rewrite LENGTH_LUPDATE'; assumption
| cbn; pose proof (ZERO_LT_dimword a); lia]].
Ltac rd_clk := rewrite ?get_var_set_clock, ?get_var_imm_with_const, ?regs_set_clock, ?code_set_clock,
?clock_set_clock, ?use_stack_set_clock, ?use_store_set_clock, ?use_alloc_set_clock.

Ltac simple_pre Hs Hr H :=
exists 0; rewrite N.add_0_r, set_clock_tr, set_clock_same;
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body];
autorewrite with tre; cbn [negb andb orb]; cbn beta iota;
stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity);
try (injection H as <- <-);
repeat match goal with
| E : orb _ _ = false |- _ => apply Bool.orb_false_iff in E as [? ?]
| E : andb _ _ = true |- _ => apply andb_prop in E as [? ?]
| E : negb _ = false |- _ => apply Bool.negb_false_iff in E
| E : negb _ = true |- _ => apply Bool.negb_true_iff in E
end;
rw_reads Hs; autorewrite with tre; cbn beta iota zeta;
repeat match goal with E : ?X = ?v |- context [?X] =>
lazymatch v with SOME _ => idtac | NONE => idtac | true => idtac | false => idtac
| left _ => idtac | right _ => idtac | FFI_return _ _ => idtac | FFI_final _ => idtac end;
rewrite E; cbn beta iota zeta end;
autorewrite with tre.


Ltac simple_exact Hs Hr H := simple_pre Hs Hr H; (eexists; split; [reflexivity|]; split; [reflexivity|]; split; [fin_sub Hs|]; fin_len).
Local Theorem lookup_IMP_lookup_compile : forall dest (s : stackSem.state a cfg_t ffi_t) x c,
lookup dest (code s) = SOME x /\ dest <> gc_stub_location ->
exists m1 n1, lookup dest (fromAList (compile c (toAList (code s)))) = SOME (FST (comp m1 n1 x)).
Proof.
intros dest s x conf [H Hd]. rewrite sptree.lookup_fromAList; unfold compile.
rewrite ALOOKUP_APPEND. unfold stubs; cbn [ALOOKUP].
destruct (decide (gc_stub_location = dest)) as [E|E]; [congruence|]. cbn beta iota.
rewrite ALOOKUP_prog_comp with (y:=x) by (rewrite sptree.ALOOKUP_toAList; exact H).
exists dest, (next_lab x 2); reflexivity.
Qed.

 
Local Theorem find_code_IMP_lookup : forall {K P : Type} dest (regs0 : fmap K (word_loc a)) (s : sptree.spt P) x,
find_code dest regs0 s = SOME x ->
exists k, lookup k s = SOME x /\ find_code (P:=P) dest regs0 = lookup k.
Proof.
intros K P [d|r] regs0 s x H; cbn [find_code] in *.
- exists d; split; [exact H|reflexivity].
- destruct (FLOOKUP regs0 r) as [[w|l1 l2]|] eqn:EF; try discriminate.
destruct (l2 =? 0) eqn:E; [|discriminate]. exists l1; split; [exact H|].
apply functional_extensionality; intros cd; cbn [find_code]; rewrite EF, E; reflexivity.
Qed.

Lemma instruction_exact (i:asm.inst a) (s t:stackSem.state a cfg_t ffi_t) regs0 :
inst i s=Some t -> regs s ⊑ regs0 -> exists R,
inst i (tr compile_rest anything c regs0 s)=Some (tr compile_rest anything c R t) /\
regs t ⊑ R /\ stack t=stack s /\ data_buffer t=data_buffer s /\ bitmaps t=bitmaps s.
Proof.
intros H sub. destruct (inst_regs i s t regs0 H sub) as (R & run & post).
destruct (inst_stack_data i s t H) as (st & db & cd & ora & bm).
exists R. unfold tr; rewrite inst_frame,run; cbn [OPTION_MAP option_map].
rewrite cd,ora,st,db,bm; repeat split; assumption.
Qed.
Lemma exact_simulation : forall (x : prog a * stackSem.state a cfg_t ffi_t) r t,
evaluate x = (r, t) -> r <> SOME Error -> alloc_arg (fst x) -> CI compile_rest c (snd x) ->
forall m n regs0, regs (snd x) ⊑ regs0 -> fixed_program (fst x)=true -> fixed_table (snd x) ->
exists ck regs1, ck=0 /\
evaluate (FST (comp n m (fst x)), set_clock (clock (snd x) + ck) (tr compile_rest anything c regs0 (snd x))) = (r, tr compile_rest anything c regs1 t) /\
regs t ⊑ regs1 /\ LBD t /\ ((forall w, r <> SOME (Halt w)) -> LST t).
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros r t H Hr Ha Hci m n regs0 Hs P T; cbn [fst snd] in *.
pose proof Hci as (Hcode & Hor & Hgc & Hua & Hlst & Hust & Hlbd & Hcomp).
rewrite evaluate_eqn in H; destruct p; cbn [evaluate_body] in H.
all: try (simple_exact Hs Hr H; fail).
1: {  
destruct (inst i s) as [s1|] eqn:Ei; [|injection H as <- _; exfalso; apply Hr; reflexivity].
injection H as <- <-. unfold LBD, LST in *.
assert (Hlbd' : LENGTH (wordSem.buffer_buffer (data_buffer s)) + (LENGTH (bitmaps s) +
wordSem.space_left (data_buffer s)) < dimword a - 1) by (clear -Hlbd; lia).
destruct (instruction_exact i s s1 regs0 Ei Hs) as (R' & E & HR & Est & Edb & Ebm).
exists 0, R'. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
replace (inst i (tr compile_rest anything c regs0 s)) with (SOME (tr compile_rest anything c R' s1)) by (symmetry; exact E).
split; [reflexivity|]. split; [exact HR|]. rewrite Est,Ebm,Edb; split; [lia|intros _; exact Hlst]. }
10: {  
destruct a0 as [ad w]; cbn beta iota in H.
destruct (word_exp s _) as [w0|] eqn:Ew; [|injection H as <- _; exfalso; apply Hr; reflexivity].
destruct (clock s =? 0) eqn:Ec; [simple_exact Hs Hr H|].
destruct (sh_mem_op_tr compile_rest anything c m0 n0 w0 (dec_clock s) t r regs0 H Hr Hs) as (R' & E & HR & Hst & Hdb & Hbm).
exists 0, R'. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
rewrite (word_exp_tr compile_rest anything c regs0 s _ w0 Ew Hs); cbn beta iota.
autorewrite with tre; rewrite Ec; cbn beta iota. rewrite E.
split; [reflexivity|]; split; [exact HR|].
unfold LBD, LST in *; rewrite Hst, Hdb, Hbm; stk_fields; split; [assumption|intros _; assumption]. }
8: {  
destruct (classical_dec _) as [Hl|Hl]; [|injection H as <- _; exfalso; apply Hr; reflexivity].
injection H as <- <-.
assert (Hl' : loc_check (fromAList (compile c (toAList (code s)))) (n1, n2))
by (apply loc_check_compile; split; [exact Hl|intros k p Hk; exact (proj1 (Hcode _ _ Hk))]).
exists 0, (regs0 |+ (n0, Loc n1 n2)). split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
autorewrite with tre. destruct (classical_dec _) as [_|Hn]; [|contradiction].
autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len. }
2: {  
cbn [alloc_arg] in Ha; apply andb_prop in Ha as [Ha1 Ha2].
rewrite fix_clock_evaluate in H. destruct (evaluate (p1, s)) as [r1 s1] eqn:E1.
pose proof (evaluate_clock _ _ _ _ E1) as Hc1.
cbn [comp]. destruct (comp n m p1) as [q1 m1] eqn:Eq1. destruct (comp n m1 p2) as [q2 m2] eqn:Eq2.
cbn [fst FST].
destruct r1 as [r1|].
- injection H as <- <-.
destruct (IH (p1, s) ltac:(stk_eval_lt) _ s1 E1 Hr Ha1 Hci m n regs0 Hs ltac:(fixed_child) ltac:(fixed_state)) as (ck & R1 & Zck & Ev & HR & Hb & Hl).
cbn [fst snd] in Ev; rewrite Eq1 in Ev; cbn [fst] in Ev.
exists ck, R1. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate, Ev.
split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl].
- destruct (IH (p1, s) ltac:(stk_eval_lt) NONE s1 E1 ltac:(discriminate) Ha1 Hci m n regs0 Hs ltac:(fixed_child) ltac:(fixed_state))
as (ck1 & R1 & Zck1 & Ev1 & HR1 & Hb1 & Hl1).
cbn [fst snd] in Ev1; rewrite Eq1 in Ev1; cbn [fst] in Ev1.
assert (Hci1 : CI compile_rest c s1) by (apply (CI_step compile_rest c p1 s s1 NONE E1 Hci Hb1); apply Hl1; discriminate).
destruct (IH (p2, s1) ltac:(stk_eval_lt) r t H Hr Ha2 Hci1 m1 n R1 HR1 ltac:(fixed_child) ltac:(fixed_state))
as (ck2 & R2 & Zck2 & Ev2 & HR2 & Hb2 & Hl2).
cbn [fst snd] in Ev2; rewrite Eq2 in Ev2; cbn [fst] in Ev2.
exists (ck1 + ck2), R2. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
pose proof (add_clock_tr q1 _ _ NONE ck2 Ev1 ltac:(discriminate)) as Ev1'.
autorewrite with stkc tre in Ev1'. rewrite N.add_assoc, set_clock_tr, Ev1'; cbn beta iota.
rewrite set_clock_tr in Ev2. rewrite Ev2.
split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2]. }
8: {  
destruct (lookup n0 (code s)) as [prog0|] eqn:El; [|injection H as <- _; exfalso; apply Hr; reflexivity].
destruct (dest_Seq prog0) as [[p0 body]|] eqn:Ed; [|injection H as <- _; exfalso; apply Hr; reflexivity].
destruct prog0; try discriminate Ed. injection Ed as -> ->.
destruct (Hcode _ _ El) as [Hng Hap]. cbn [alloc_arg] in Hap; apply andb_prop in Hap as [_ Hab].
destruct (lookup_IMP_lookup_compile n0 s (Seq p0 body) c (conj El Hng)) as (m1 & n1 & Elc).
cbn [comp] in Elc. destruct (comp m1 n1 p0) as [q0 m2] eqn:Eq0.
destruct (comp m1 m2 body) as [qb m3] eqn:Eqb. cbn [fst FST] in Elc.
destruct (clock s =? 0) eqn:Ec.
- injection H as <- <-. exists 0, FEMPTY. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
autorewrite with tre; rewrite Elc; cbn [dest_Seq]; cbn beta iota; rewrite Ec; autorewrite with tre.
split; [reflexivity|]; split; [fin_sub Hs|]; fin_len.
- destruct (evaluate (body, dec_clock s)) as [r1 s1] eqn:E1.
destruct (bad_fun_return r1) eqn:Eb; [injection H as <- _; exfalso; apply Hr; reflexivity|].
injection H as <- <-.
destruct (IH (body, dec_clock s) ltac:(stk_eval_lt) r1 s1 E1 Hr Hab Hci m2 m1 regs0 Hs ltac:(fixed_child) ltac:(fixed_state))
as (ck & R1 & Zck & Ev & HR & Hb & Hl).
cbn [fst snd] in Ev; rewrite Eqb in Ev; cbn [fst] in Ev.
exists ck, R1. split; [lia|].
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
rd_clk; autorewrite with tre; rewrite Elc; cbn [dest_Seq]; cbn beta iota.
replace ((clock s + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ec; lia).
rewrite ?dec_set_clock_tr, ?dec_set_clock_tr' by (apply N.eqb_neq in Ec; exact Ec).
rewrite Ev, Eb. split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
4: {  
stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity); subst.
3:{ injection H as <- <-. exists 0, regs0. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
rw_reads Hs; cbn beta iota. rewrite E3; cbn beta iota.
split; [reflexivity|]; split; [exact Hs|]; fin_len. }
all: cbn [find_code] in E4; destruct (Hcode _ _ E4) as [Hng Hap];
destruct (lookup_IMP_lookup_compile n2 s p c (conj E4 Hng)) as (mm1 & nn1 & Elc);
destruct (comp mm1 nn1 p) as [q m2] eqn:Eq; cbn [fst FST] in Elc.
- injection H as <- <-. exists 0, FEMPTY. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
rw_reads Hs; cbn beta iota. rewrite E3. cbn [find_code]. autorewrite with tre. rewrite Elc; cbn beta iota.
rewrite E5. autorewrite with tre.
split; [reflexivity|]; split; [fin_sub Hs|]; fin_len.
- injection H as <- <-.
destruct (IH (p, dec_clock s) ltac:(stk_eval_lt) o s0 E6 Hr Hap Hci nn1 mm1 regs0 Hs ltac:(fixed_child) ltac:(fixed_state))
as (ck & R1 & Zck & Ev & HR & Hb & Hl).
cbn [fst snd] in Ev; rewrite Eq in Ev; cbn [fst] in Ev.
exists ck, R1. split; [lia|].
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
rd_clk; rw_reads Hs; cbn beta iota. rewrite E3. cbn [find_code]. rd_clk; autorewrite with tre.
rewrite Elc; cbn beta iota.
replace ((clock s + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in E5; lia).
rewrite ?dec_set_clock_tr, ?dec_set_clock_tr' by (apply N.eqb_neq in E5; exact E5).
rewrite Ev, E7. split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
2: {  
cbn [alloc_arg] in Ha; apply andb_prop in Ha as [Ha1 Ha2].
cbn [comp]. destruct (comp n m p1) as [q1 m1] eqn:Eq1. destruct (comp n m1 p2) as [q2 m2] eqn:Eq2.
cbn [fst FST].
stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity).
- destruct (IH (p1, s) ltac:(stk_eval_lt) r t H Hr Ha1 Hci m n regs0 Hs ltac:(fixed_child) ltac:(fixed_state)) as (ck & R1 & Zck & Ev & HR & Hb & Hl).
cbn [fst snd] in Ev; rewrite Eq1 in Ev; cbn [fst] in Ev.
exists ck, R1. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rd_clk.
rewrite (get_var_tr compile_rest anything c regs0 _ _ _ E Hs).
rewrite (get_var_imm_tr compile_rest anything c regs0 _ _ _ E0 Hs). rewrite E1.
split; [exact Ev|]. split; [exact HR|]. split; [exact Hb|exact Hl].
- destruct (IH (p2, s) ltac:(stk_eval_lt) r t H Hr Ha2 Hci m1 n regs0 Hs ltac:(fixed_child) ltac:(fixed_state)) as (ck & R1 & Zck & Ev & HR & Hb & Hl).
cbn [fst snd] in Ev; rewrite Eq2 in Ev; cbn [fst] in Ev.
exists ck, R1. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rd_clk.
rewrite (get_var_tr compile_rest anything c regs0 _ _ _ E Hs).
rewrite (get_var_imm_tr compile_rest anything c regs0 _ _ _ E0 Hs). rewrite E1.
split; [exact Ev|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
2: {  
cbn [alloc_arg] in Ha.
rewrite fix_clock_evaluate in H. destruct (evaluate (p, s)) as [r1 s1] eqn:E1.
pose proof (evaluate_clock _ _ _ _ E1) as Hc1.
cbn [comp]. destruct (comp n m p) as [q1 m1] eqn:Eq1. cbn [fst FST].
destruct (cont_loop r1) eqn:Ecl.
- assert (Hr1 : r1 <> SOME Error) by (destruct r1 as [[]|]; cbn in Ecl; congruence).
destruct (IH (p, s) ltac:(stk_eval_lt) r1 s1 E1 Hr1 Ha Hci m n regs0 Hs ltac:(fixed_child) ltac:(fixed_state)) as (ck1 & R1 & Zck1 & Ev1 & HR1 & Hb1 & Hl1).
cbn [fst snd] in Ev1; rewrite Eq1 in Ev1; cbn [fst] in Ev1.
assert (Hnh : forall w, r1 <> SOME (Halt w)) by (intros w ->; discriminate Ecl).
destruct (clock s1 =? 0) eqn:Ez.
+ injection H as <- <-. exists ck1, FEMPTY. split; [lia|].
rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate, Ev1; cbn beta iota.
rewrite Ecl; autorewrite with tre; rewrite Ez. autorewrite with tre.
split; [reflexivity|]. split; [fin_sub Hs|]. fin_len.
+ assert (Hci1 : CI compile_rest c s1) by (apply (CI_step compile_rest c p s s1 r1 E1 Hci Hb1 (Hl1 Hnh))).
destruct (IH (STOP (Loop p), dec_clock s1) ltac:(stk_eval_lt) r t H Hr Ha
(CI_dec_clock compile_rest c s1 Hci1)
m n R1 HR1 ltac:(fixed_child) ltac:(fixed_state)) as (ck2 & R2 & Zck2 & Ev2 & HR2 & Hb2 & Hl2).
cbn [fst snd] in Ev2. unfold stackSem.STOP in Ev2 |- *. cbn [comp] in Ev2. rewrite Eq1 in Ev2. cbn [fst] in Ev2.
exists (ck1 + ck2), R2. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
pose proof (add_clock_tr q1 _ _ r1 ck2 Ev1 ltac:(intros ->; discriminate Ecl)) as Ev1'.
autorewrite with stkc tre in Ev1'. rewrite N.add_assoc, set_clock_tr, Ev1'; cbn beta iota.
rewrite Ecl. autorewrite with tre. rewrite clock_set_clock.
replace ((clock s1 + ck2 =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ez; lia).
unfold stackSem.STOP. rewrite (dec_set_clock_tr' compile_rest anything c R1 s1 ck2) by (apply N.eqb_neq in Ez; exact Ez).
rewrite Ev2. split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
- injection H as <- <-.
assert (Hr1 : r1 <> SOME Error) by (intros ->; apply Hr; reflexivity).
destruct (IH (p, s) ltac:(stk_eval_lt) r1 s1 E1 Hr1 Ha Hci m n regs0 Hs ltac:(fixed_child) ltac:(fixed_state)) as (ck1 & R1 & Zck1 & Ev1 & HR1 & Hb1 & Hl1).
cbn [fst snd] in Ev1; rewrite Eq1 in Ev1; cbn [fst] in Ev1.
exists ck1, R1. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate, Ev1; cbn beta iota.
rewrite Ecl. split; [reflexivity|]. split; [exact HR1|]. split; [exact Hb1|].
intros Hh; apply Hl1; intros w ->; apply (Hh w); reflexivity. }
2: { discriminate P. }
2: {  
rename n0 into t1, n1 into t2.
unfold is_true in Hua; rewrite Hua in H; cbn [negb andb] in H.
destruct (use_store s) eqn:Eus; cbn [negb] in H; [|injection H as <- _; exfalso; apply Hr; reflexivity].
destruct o as [loc|].
- discriminate P.
- cbn [IS_SOME check_store_consts_opt negb] in H.
destruct (store_const_sem_tr compile_rest anything c t1 t2 s t r regs0 H Hr Hs Hua) as (R' & E & HR & Hst & Hbm & Hdb).
exists 0, R'. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body]. autorewrite with tre.
cbn [negb andb IS_SOME check_store_consts_opt]. rewrite E.
split; [reflexivity|]. split; [exact HR|]. unfold LBD, LST in *; rewrite Hst, Hbm, Hdb.
split; [exact Hlbd|intros _; exact Hlst]. }
2: { discriminate P. }
1: {  
rename o into ret, s0 into dest, o0 into h.
destruct ret as [[ret_handler [lr [l1 l2]]]|].
2:{  
destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef;
[|injection H as <- _; exfalso; apply Hr; reflexivity].
destruct (bool_decide (h = NONE)) eqn:Eh; cbn [negb] in H; [|injection H as <- _; exfalso; apply Hr; reflexivity].
apply bool_decide_spec in Eh; subst h.
destruct (find_code_IMP_lookup dest (regs s) (code s) prog0 Ef) as (k & Ek & Efk).
destruct (Hcode _ _ Ek) as [Hng Hap].
destruct (lookup_IMP_lookup_compile k s prog0 c (conj Ek Hng)) as (m1 & n1 & Elc).
assert (Ef' : find_code dest regs0 (fromAList (compile c (toAList (code s)))) = SOME (FST (comp m1 n1 prog0))).
{ apply (find_code_regs_SUBMAP (regs s) regs0). split; [exact Hs|]. rewrite Efk; exact Elc. }
destruct (comp m1 n1 prog0) as [q mq] eqn:Eq. cbn [fst FST] in Ef'.
cbn [comp fst FST].
destruct (clock s =? 0) eqn:Ec.
- injection H as <- <-. exists 0, FEMPTY. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
rewrite evaluate_eqn; cbn [evaluate_body]. autorewrite with tre. rewrite Ef'; cbn beta iota.
rewrite (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl); cbn [negb].
rewrite Ec. autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len.
- rewrite fix_clock_evaluate in H. destruct (evaluate (prog0, dec_clock s)) as [r1 s1] eqn:E1.
destruct (bad_fun_return r1) eqn:Eb; [injection H as <- _; exfalso; apply Hr; reflexivity|].
injection H as <- <-.
destruct (IH (prog0, dec_clock s) ltac:(stk_eval_lt) r1 s1 E1 Hr Hap (CI_dec_clock compile_rest c s Hci) n1 m1 regs0 Hs ltac:(fixed_child) ltac:(fixed_state))
as (ck & R1 & Zck & Ev & HR & Hb & Hl).
cbn [fst snd] in Ev; rewrite Eq in Ev; cbn [fst] in Ev.
exists ck, R1. split; [lia|]. rewrite evaluate_eqn; cbn [evaluate_body]. rd_clk. autorewrite with tre.
rewrite Ef'; cbn beta iota.
rewrite (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl); cbn [negb].
replace ((clock s + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ec; lia).
rewrite ?dec_set_clock_tr, ?dec_set_clock_tr' by (apply N.eqb_neq in Ec; exact Ec).
rewrite fix_clock_evaluate, Ev, Eb.
split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
 
cbn [alloc_arg] in Ha; apply andb_prop in Ha as [Har Hah].
destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef;
[|injection H as <- _; exfalso; apply Hr; reflexivity].
destruct (find_code_IMP_lookup dest (regs s \\ lr) (code s) prog0 Ef) as (k & Ek & Efk).
destruct (Hcode _ _ Ek) as [Hng Hap].
destruct (lookup_IMP_lookup_compile k s prog0 c (conj Ek Hng)) as (mc & nc & Elc).
assert (Ef' : find_code dest (regs0 \\ lr) (fromAList (compile c (toAList (code s)))) =
SOME (FST (comp mc nc prog0))).
{ apply (find_code_regs_SUBMAP (regs s \\ lr) (regs0 \\ lr)). split; [apply SUBMAP_DOMSUB_both, Hs|].
rewrite Efk; exact Elc. }
destruct (comp mc nc prog0) as [q mq] eqn:Eq. cbn [fst FST] in Ef'.
cbn [comp]. destruct (comp n m ret_handler) as [q1 m1] eqn:Eq1.
assert (Hcomp_h : exists hq m2, (match h with
| SOME (p2, (k1, k2)) => let '(q2, m0) := comp n m1 p2 in (Call (SOME (q1, (lr, (l1, l2)))) dest (SOME (q2, (k1, k2))), m0)
| NONE => (Call (SOME (q1, (lr, (l1, l2)))) dest NONE, m1) end) = (Call (SOME (q1, (lr, (l1, l2)))) dest hq, m2) /\
match h with NONE => hq = NONE | SOME (p2, (k1, k2)) => hq = SOME (FST (comp n m1 p2), (k1, k2)) end).
{ destruct h as [[p2 [k1 k2]]|]; [destruct (comp n m1 p2) as [q2 m2] eqn:Eq2; eexists _, _; split; reflexivity|].
eexists _, _; split; reflexivity. }
destruct Hcomp_h as (hq & m2 & Ecomp & Ehq). rewrite Ecomp; cbn [fst FST].
destruct (clock s =? 0) eqn:Ec.
{ injection H as <- <-. exists 0, FEMPTY. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
rewrite evaluate_eqn; cbn [evaluate_body]. autorewrite with tre. rewrite Ef'; cbn beta iota.
rewrite Ec. autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len. }
rewrite fix_clock_evaluate in H.
destruct (evaluate (prog0, dec_clock (set_var lr (Loc l1 l2) s))) as [r1 s2] eqn:E1.
pose proof (evaluate_clock _ _ _ _ E1) as Hc1.
assert (Hsv : regs (dec_clock (set_var lr (Loc l1 l2) s)) ⊑ regs0 |+ (lr, Loc l1 l2))
by (cbn [regs dec_clock set_clock set_var set_regs]; apply SUBMAP_FUPDATE_both, Hs).
pose proof (CI_dec_clock compile_rest c _ (CI_set_var compile_rest c s lr (Loc l1 l2) Hci)) as Hci0.
destruct r1 as [r1|]; [|injection H as <- _; exfalso; apply Hr; reflexivity].
assert (Hr1 : SOME r1 <> SOME Error)
by (destruct r1; try discriminate; injection H as <- _; exfalso; apply Hr; reflexivity).
destruct (IH (prog0, dec_clock (set_var lr (Loc l1 l2) s)) ltac:(stk_eval_lt) (SOME r1) s2 E1 Hr1 Hap Hci0
nc mc (regs0 |+ (lr, Loc l1 l2)) Hsv ltac:(fixed_child) ltac:(fixed_state)) as (ck1 & R1 & Zck1 & Ev1 & HR1 & Hb1 & Hl1).
cbn [fst snd] in Ev1; rewrite Eq in Ev1; cbn [fst] in Ev1.
Local Ltac call_pre Ef' Ec ck :=
rewrite evaluate_eqn; cbn [evaluate_body]; rd_clk; autorewrite with tre; rewrite Ef'; cbn beta iota;
replace ((clock _ + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ec; lia);
rewrite fix_clock_evaluate;
rewrite ?dec_set_var_clock_tr, ?dec_set_var_clock_tr' by (apply N.eqb_neq in Ec; exact Ec).
Local Ltac pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1 :=
exists ck1, R1; split; [lia|]; call_pre Ef' Ec ck1; rewrite Ev1; cbn beta iota;
(split; [reflexivity|]); (split; [exact HR1|]); (split; [exact Hb1|exact Hl1]).
Local Ltac compose_clk Ev1 ck2 :=
let Ev1' := fresh "Ev1'" in
pose proof (add_clock_tr _ _ _ _ ck2 Ev1 ltac:(discriminate)) as Ev1';
rewrite ?clock_set_clock, ?set_clock_set_clock, ?clock_tr in Ev1';
rewrite N.add_assoc, Ev1'; cbn beta iota.
destruct r1 as [x|x|bn|bn|w| |f| ]; try (exfalso; apply Hr1; reflexivity);
try (cbn beta iota in H; injection H as <- _; exfalso; apply Hr; reflexivity).
-  
cbn beta iota in H.
destruct (negb (bool_decide (x = Loc l1 l2))) eqn:Ex; [injection H as <- _; exfalso; apply Hr; reflexivity|].
assert (Hci2 : CI compile_rest c s2) by (apply (CI_step compile_rest c _ _ s2 _ E1 Hci0 Hb1), Hl1; intros w0; discriminate).
destruct (IH (ret_handler, s2) ltac:(stk_eval_lt) r t H Hr Har Hci2 m n R1 HR1 ltac:(fixed_child) ltac:(fixed_state))
as (ck2 & R2 & Zck2 & Ev2 & HR2 & Hb2 & Hl2).
cbn [fst snd] in Ev2; rewrite Eq1 in Ev2; cbn [fst] in Ev2.
exists (ck1 + ck2), R2. split; [lia|]. call_pre Ef' Ec (ck1 + ck2). compose_clk Ev1 ck2.
rewrite Ex; rewrite Ev2.
split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
-  
cbn beta iota in H. destruct h as [[hp [k1 k2]]|]; subst hq.
+ destruct (negb (bool_decide (x = Loc k1 k2))) eqn:Ex; [injection H as <- _; exfalso; apply Hr; reflexivity|].
assert (Hci2 : CI compile_rest c s2) by (apply (CI_step compile_rest c _ _ s2 _ E1 Hci0 Hb1), Hl1; intros w0; discriminate).
destruct (IH (hp, s2) ltac:(stk_eval_lt) r t H Hr Hah Hci2 m1 n R1 HR1 ltac:(fixed_child) ltac:(fixed_state))
as (ck2 & R2 & Zck2 & Ev2 & HR2 & Hb2 & Hl2).
cbn [fst snd] in Ev2.
exists (ck1 + ck2), R2. split; [lia|]. call_pre Ef' Ec (ck1 + ck2). compose_clk Ev1 ck2.
rewrite Ex; rewrite Ev2.
split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
+ injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1.
- injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1.
- injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1.
- injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1. }
Qed.

Theorem allocation_entry s start fuel r u :
CI compile_rest c s -> fixed_table s ->
evaluate (Call None (inl start) None,set_clock fuel s)=(r,u) -> r<>Some Error ->
exists v, evaluate (Call None (inl start) None,set_clock fuel (tr compile_rest anything c (regs s) s))=(r,v) /\ ffi v=ffi u.
Proof.
intros invariant fixed run ok.
destruct (exact_simulation (Call None (inl start) None,set_clock fuel s) r u run ok eq_refl invariant 0 0 (regs s)
(SUBMAP_REFL _) eq_refl fixed) as (ck & regs1 & -> & exec & _).
cbn [fst snd FST comp] in exec. rewrite N.add_0_r,set_clock_tr,set_clock_same in exec.
exists (tr compile_rest anything c regs1 u); split; [exact exec|reflexivity].
Qed.
End ExactAllocation.
End ExactAllocation.

Module Qbxu.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaC5.

Import QaEb.
Import QaMg QaEP Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiO QaGz.



Import FrontendWords.
Import QaPu QbgQ.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import QaZ7 Qbn9.



Import QbqV QbqW.

Import stackSem.
Import Qbug Qbuh Qboa ExactAllocation.

Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList RawCalls.rawCalls ->
(forall i, fst (snd (stackSem.compile_oracle s i))=[]) -> fixed_table s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L; apply ALOOKUP_In in L.
pose proof raw_allocation_free as approved. apply List.forallb_forall with (x:=(idx,p)) in approved; [exact approved|exact L].
- intros i k p H; rewrite oracle in H; discriminate.
Qed.
End Qbxu.

Module QbTU.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.


Definition direct_outside (blocked:N) (dest:N+N) :=
match dest with inl i=>negb(N.eqb i blocked)|inr _=>false end.
Fixpoint removable {a} blocked (p : prog a) : bool :=
match p with
| Alloc _ | StoreConsts _ _ _ | Install _ _ _ _ _=>false
| Seq p q | If _ _ _ p q=>removable blocked p && removable blocked q
| Loop p=>removable blocked p
| Call r dest h=>direct_outside blocked dest &&
(match r with Some(q,_)=>removable blocked q|None=>true end) &&
(match h with Some(q,_)=>removable blocked q|None=>true end)
| JumpLower _ _ n | RawCall n=>negb (N.eqb n blocked)
| _=>true end.
Definition removable_table {a} blocked (ds:list (N*prog a)) :=
List.forallb (fun f=>N.eqb (fst f) blocked || removable blocked (snd f)) ds.
Definition reachable_code {a} blocked (code0:spt (prog a)) :=
forall n p, lookup n code0=Some p -> n<>blocked -> removable blocked p=true.
Lemma reflected_table {a} blocked (ds:list (N*prog a)) :
removable_table blocked ds=true -> reachable_code blocked (fromAList ds).
Proof.
intros H n p L outside. unfold removable_table in H. rewrite sptree.lookup_fromAList in L; apply ALOOKUP_In in L.
apply List.forallb_forall with (x:=(n,p)) in H; [|exact L].
cbn [fst snd] in H. rewrite (proj2 (N.eqb_neq _ _) outside) in H; exact H.
Qed.
Lemma find_removable {a} (s:spt (prog a)) (regs:fmap N (word_loc a)) blocked dest p :
reachable_code blocked s -> direct_outside blocked dest=true -> find_code dest regs s=Some p -> removable blocked p=true.
Proof.
destruct dest as [i|j]; [|discriminate 2]. intros T ok L.
apply negb_true_iff,N.eqb_neq in ok. exact (T i p L ok).
Qed.
End QbTU.

Module QcgF.
Import Base.
Import QbTU.

Open Scope N_scope.
Example reachable_removal_fragment : removable_table 6 StackAllocation.allocated=true.
Proof. vm_compute. reflexivity. Qed.
End QcgF.

Module QcI5.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.



Import stack_removeProof.
Fixpoint neutral {a} (p:prog a) : bool :=
match p with
| Seq p q | If _ _ _ p q => neutral p && neutral q
| Skip | Inst _ | Return _ | Raise _ | stackLang.Break _ | stackLang.Continue _ | stackLang.Halt _
| LocValue _ _ _ | CodeBufferWrite _ _ | FFI _ _ _ _ _ _ => true
| _ => false end.
Lemma neutral_clock {a c F} (p:prog a) : neutral p=true -> forall (t:state a c F) r u,
evaluate (p,t)=(r,u) -> clock u=clock t /\ r<>Some TimeOut.
Proof.
induction p; intros ok t res u E; cbn [neutral] in ok; try discriminate ok.
all: rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
all: try solve [stk_split E; injection E as <- <-; try match goal with H:inst _ _=Some _ |- _=>pose proof (proj1 (proj2 (inst_const _ _ _ H))) end; stk_fields; split; first [assumption|reflexivity|discriminate]].
- destruct (inst i t) as [x|] eqn:I; injection E as <- <-; split; first [exact (proj1 (proj2 (stackProps.inst_const _ _ _ I)))|reflexivity|discriminate].
- apply andb_prop in ok as [A B]. rewrite fix_clock_evaluate in E.
destruct (evaluate (p1,t)) as [r v] eqn:V. destruct (IHp1 A _ _ _ V) as [C T].
destruct r; [injection E as <- <-; auto|]. rewrite <- C. exact (IHp2 B _ _ _ E).
- apply andb_prop in ok as [A B]. destruct (get_var n t) as [x|],(get_var_imm r t) as [y|]; try (injection E as <- <-; split; [reflexivity|discriminate]).
destruct (wordSem.word_cmp _ x y) as [[|]|]; [eapply IHp1|eapply IHp2|injection E as <- <-; split]; first [eassumption|reflexivity|discriminate].
Qed.
Lemma neutral_removal {a c F} jump off k (p:prog a) (s t:state a c F) r u :
neutral (stack_remove.comp jump off k p)=true -> evaluate(p,s)=(r,u) -> r<>Some Error ->
state_rel jump off k s t -> reg_bound p k=true ->
exists v, evaluate(stack_remove.comp jump off k p,t)=(r,v) /\ cc_post jump off k r u v.
Proof.
intros fixed src good rel regs.
destruct (comp_correct_gen jump off k (p,s) r u t src good rel regs) as (ck & w & sim & post).
destruct (evaluate (stack_remove.comp jump off k p,t)) as [z v] eqn:E.
destruct (neutral_clock _ fixed _ _ _ E) as [same nt].
pose proof (evaluate_add_clock ck _ _ _ _ (conj E nt)) as lifted.
cbn [fst] in sim; rewrite N.add_comm in sim. rewrite lifted in sim; injection sim as <- <-.
exists v; split; [reflexivity|].
pose proof (sr_clock _ _ _ _ _ rel) as initial. pose proof (evaluate_clock _ _ _ _ src) as spent.
destruct z as [[| | | | | | |]|]; cbn [cc_post] in post |- *; try exact post.
all: pose proof (sr_clock _ _ _ _ _ post) as endclk; change (clock v+ck=clock u) in endclk;
assert (ck=0) by lia; subst ck; rewrite N.add_0_r,set_clock_same in post; exact post.
Qed.
Lemma alloc_neutral {a} fuel k : forall n, neutral (@stack_remove.stack_alloc_f a fuel false k n)=true.
Proof. induction fuel; intros n; [reflexivity|]. cbn [stack_remove.stack_alloc_f].
destruct (n=?0), (n<=?stack_remove.max_stack_alloc); try reflexivity.
change (@neutral a (stack_remove.stack_alloc_f fuel false k (n-stack_remove.max_stack_alloc))=true); apply IHfuel.
Qed.
Lemma free_neutral {a} fuel k : forall n, neutral (@stack_remove.stack_free_f a fuel k n)=true.
Proof. induction fuel; intros n; [reflexivity|]. cbn [stack_remove.stack_free_f].
destruct (n=?0), (n<=?stack_remove.max_stack_alloc); try reflexivity. apply IHfuel.
Qed.
Lemma shifts_neutral {a} fuel k : forall n,
neutral (@stack_remove.upshift_f a fuel k n)=true /\ neutral (@stack_remove.downshift_f a fuel k n)=true.
Proof. induction fuel; intro n; [split; reflexivity|]. cbn [stack_remove.upshift_f stack_remove.downshift_f].
destruct (n<=?stack_remove.max_stack_alloc); [split; reflexivity|apply IHfuel].
Qed.
Definition neutral_primitive {a} (p:prog a) :=
match p with Call _ _ _ | Seq _ _ | If _ _ _ _ _ | Loop _ | JumpLower _ _ _ | RawCall _
| Alloc _ | Install _ _ _ _ _ | StoreConsts _ _ _ | Tick | ShMemOp _ _ _ =>false | _=>true end.
Lemma neutral_translation {a} off k (p:prog a) : neutral_primitive p=true -> neutral (stack_remove.comp false off k p)=true.
Proof.
destruct p; cbn [neutral_primitive]; intro P; try discriminate P; cbn [stack_remove.comp]; try reflexivity.
all: repeat match goal with |- context[if ?b then _ else _]=>destruct b end; try reflexivity.
all: try apply alloc_neutral; try apply free_neutral.
all: unfold stack_remove.stack_store,stack_remove.stack_load,stack_remove.upshift,stack_remove.downshift;
cbn [neutral]; rewrite ?(proj1 (shifts_neutral _ _ _)),?(proj2 (shifts_neutral _ _ _)); reflexivity.
Qed.
End QcI5.

Module Qc6S.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.



Import stack_removeProof.
Import QcI5 QbTU.
Section Leaves.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump:bool) (off:word a * word a) (k:N).
Definition exact_post (p:prog a) r s t := exists v,
evaluate(stack_remove.comp jump off k p,t)=(r,v) /\ cc_post jump off k r s v.
Lemma tick_exact s1 r s2 t1 :
evaluate (Tick, s1) = (r, s2) -> state_rel jump off k s1 t1 -> exact_post Tick r s2 t1.
Proof.
intros He H. rewrite ev_tick_eq in He. pose proof (sr_clock _ _ _ _ _ H) as Hc.
destruct (clock s1 =? 0) eqn:Ec; injection He as <- <-.
- exists (empty_env t1); split; [cbn [stack_remove.comp]; rewrite ev_tick_eq, Hc, Ec; reflexivity|].
exact (sr_ffi _ _ _ _ _ H).
- exists (dec_clock t1); split; [cbn [stack_remove.comp]; rewrite ev_tick_eq, Hc, Ec; reflexivity|].
apply state_rel_dec_clock, H.
Qed.
Lemma shared_exact op rg ad w s1 r s2 t1 :
evaluate (ShMemOp op rg (Addr ad w), s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
reg_bound (ShMemOp op rg (Addr ad w) : prog a) k = true -> exact_post (ShMemOp op rg (Addr ad w)) r s2 t1.
Proof.
intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2]. apply N.ltb_lt in Hb1, Hb2.
rewrite ev_shmemop_eq in He. rewrite <- (sr_exp_addr _ _ _ _ _ _ _ H Hb2) in He.
destruct (word_exp t1 (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [ad'|] eqn:Ea;
[|injection He as <- <-; congruence].
rewrite <- (sr_clock _ _ _ _ _ H) in He.
destruct (clock t1 =? 0) eqn:Ec.
- injection He as <- <-. exists (empty_env t1); split.
+ cbn [stack_remove.comp]. rewrite ev_shmemop_eq, Ea, Ec. reflexivity.
+ exact (sr_ffi _ _ _ _ _ H).
- destruct (sh_mem_op_rel jump off k op rg ad' _ _ r s2 (state_rel_dec_clock _ _ _ _ _ H) Hb1 He Hr) as (t' & Et & Hf & Hs).
exists t'; split.
+ cbn [stack_remove.comp]. rewrite ev_shmemop_eq, Ea, Ec. exact Et.
+ destruct r as [[]|]; cbn [cc_post]; try exact Hf; try (exfalso; apply Hr; reflexivity); try (apply Hs; reflexivity).
all: exfalso; revert He; unfold sh_mem_op, sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte,
sh_mem_load16, sh_mem_store16, sh_mem_load32, sh_mem_store32; destruct op;
repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbv beta iota;
intros E; injection E; intros; discriminate.
Qed.

End Leaves.
End Qc6S.

Module Qc6T.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

Import QcI5 Qc6S QbTU.

Open Scope fmap_scope.

Import stack_removeProof.
Section Reach.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Variable blocked:N.
Definition valid_state s := reachable_code blocked (code s) /\ (forall n, FST (SND(compile_oracle s n))=[]).
Lemma valid_state_step p s r u : evaluate(p,s)=(r,u) -> valid_state s -> valid_state u.
Proof.
intros E [C O]. destruct (evaluate_code_bitmaps p s r u E) as (k & Eo & Ec & _).
split.
- intros n q L outside; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (C n q L outside)|].
apply in_map_iff in M as (x & <- & M); apply In_GENLIST_iff in M as (i & bound & ->).
cbn in L; rewrite O in L; discriminate.
- intro i; rewrite Eo; unfold shift_seq; apply O.
Qed.

Local Theorem find_code_lemma : forall jump off k (s t1:state a c ffi_t) dest x,
state_rel jump off k s t1 /\
match dest with inl _ => True | inr i => i < k end /\
find_code dest (regs s) (code s) = SOME x ->
find_code dest (regs t1) (code t1) = SOME (stack_remove.comp jump off k x) /\ reg_bound x k.
Proof.
intros jump off k s t1 dest x (H & Hd & Hf). unfold state_rel in H; destruct_ands.
match goal with H0 : code_rel _ _ _ _ _ |- _ => destruct H0 as [Hcr _] end.
destruct dest as [l|r]; cbn [find_code] in Hf |- *.
- destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
- match goal with Hr : forall n, n < k -> _ |- _ => rewrite (Hr r Hd) end.
destruct (FLOOKUP (regs s) r) as [[w|l n0]|]; try discriminate Hf.
destruct (n0 =? 0); [|discriminate Hf].
destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
Qed.


Local Theorem find_code_lemma2 : forall jump off k (s t1:state a c ffi_t) dest x x1,
state_rel jump off k s t1 /\
match dest with inl _ => True | inr i => i < k end /\
find_code dest (regs s \\ x1) (code s) = SOME x ->
find_code dest (regs t1 \\ x1) (code t1) = SOME (stack_remove.comp jump off k x) /\ reg_bound x k.
Proof.
intros jump off k s t1 dest x x1 (H & Hd & Hf). unfold state_rel in H; destruct_ands.
match goal with H0 : code_rel _ _ _ _ _ |- _ => destruct H0 as [Hcr _] end.
destruct dest as [l|r]; cbn [find_code] in Hf |- *.
- destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
- rewrite DOMSUB_FLOOKUP_THM in Hf |- *.
match goal with Hr : forall n, n < k -> _ |- _ => rewrite (Hr r Hd) end.
destruct (decide (x1 = r)); [discriminate Hf|].
destruct (FLOOKUP (regs s) r) as [[w|l n0]|]; try discriminate Hf.
destruct (n0 =? 0); [|discriminate Hf].
destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
Qed.
Variables (jump:bool) (off:word a*word a) (k:N).
Definition zero_run (p:prog a) r s t := exists ck v, ck=0 /\
evaluate(stack_remove.comp jump off k p,set_clock (ck+clock t) t)=(r,v) /\ cc_post jump off k r s v.
Lemma with_zero p r s t v : evaluate(stack_remove.comp jump off k p,t)=(r,v) -> cc_post jump off k r s v -> zero_run p r s t.
Proof. intros E P; exists 0,v; split; [reflexivity|]. rewrite N.add_0_l,set_clock_same; auto. Qed.
Definition rec_price (x:prog a*state a c ffi_t) :=
forall y,eval_lt y x -> forall r u t, evaluate y=(r,u) -> r<>Some Error ->
state_rel jump off k (snd y) t -> reg_bound (fst y) k=true -> @removable a blocked (fst y)=true -> valid_state (snd y) -> zero_run (fst y) r u t.
Ltac reached_table := cbn [snd]; repeat match goal with |- valid_state (dec_clock ?s)=>change (valid_state s) | |- valid_state (set_var _ _ ?s)=>change (valid_state s) end;
first [assumption|eapply valid_state_step; eassumption].
Ltac reached_body := cbn [fst]; first [assumption|
match goal with T:valid_state ?s, E:find_code ?dest _ (code ?s)=Some ?p |- removable _ ?p=true =>
eapply find_removable; [exact (proj1 T)|assumption|exact E] end].
Lemma exact_seq p1 p2 s1 r s2 t1 (IH : rec_price (Seq p1 p2, s1)) :
evaluate (Seq p1 p2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
reg_bound (Seq p1 p2) k = true -> @removable a blocked (Seq p1 p2)=true -> valid_state s1 -> zero_run (Seq p1 p2) r s2 t1.
Proof.
intros He Hr H Hb valid T; cbn [removable] in valid; repeat match goal with P:is_true (_ && _) |- _=> apply andb_prop in P as [? ?] | P:(_ && _)=true |- _=>apply andb_prop in P as [? ?] end. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2].
rewrite ev_seq in He. destruct (evaluate (p1, s1)) as [res s'] eqn:E1.
assert (Hres : res <> SOME Error) by (destruct res; [injection He as -> _; exact Hr|discriminate]).
assert (Hlt1 : eval_lt (p1, s1) (Seq p1 p2, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
destruct (IH (p1, s1) Hlt1 res s' t1 E1 Hres H Hb1 ltac:(reached_body) ltac:(reached_table)) as (ck & t2 & Zt2 & E2 & P2). cbn [fst] in E2.
destruct res as [x|].
- injection He as <- <-. exists ck, t2. split; [lia|]. split; [cbn [stack_remove.comp]; apply ev_seq_some; exact E2|exact P2].
- cbn [cc_post] in P2. pose proof (evaluate_clock _ _ _ _ E1) as Hc.
assert (Hlt2 : eval_lt (p2, s') (Seq p1 p2, s1)).
{ destruct (N.eq_dec (clock s') (clock s1)) as [Ec|Ec]; [right; cbn [fst snd psize]; split; [exact Ec|lia]|left; cbn [snd]; lia]. }
destruct (IH (p2, s') Hlt2 r s2 t2 He Hr P2 Hb2 ltac:(reached_body) ltac:(reached_table)) as (ck' & t3 & Zt3 & E3 & P3).
exists (ck + ck'), t3. split; [lia|]. split; [|exact P3]. cbn [stack_remove.comp].
rewrite (ev_seq_none _ _ _ _ (add_clock_none _ _ _ ck ck' E2)). rewrite N.add_comm. exact E3.
Qed.

Lemma exact_if cmp0 rg ri p1 p2 s1 r s2 t1 (IH : rec_price (If cmp0 rg ri p1 p2, s1)) :
evaluate (If cmp0 rg ri p1 p2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
reg_bound (If cmp0 rg ri p1 p2) k = true -> @removable a blocked (If cmp0 rg ri p1 p2)=true -> valid_state s1 -> zero_run (If cmp0 rg ri p1 p2) r s2 t1.
Proof.
intros He Hr H Hb valid T; cbn [removable] in valid; repeat match goal with P:is_true (_ && _) |- _=> apply andb_prop in P as [? ?] | P:(_ && _)=true |- _=>apply andb_prop in P as [? ?] end. cbn [reg_bound] in Hb.
apply andb_true_iff in Hb as [Hb Hb2]. apply andb_true_iff in Hb as [Hb Hb1].
apply andb_true_iff in Hb as [Hrg Hri]. apply N.ltb_lt in Hrg.
assert (Gi : forall C, get_var_imm ri (set_clock C t1) = get_var_imm ri s1).
{ intros C. destruct ri as [n|w]; cbn [get_var_imm]; [|reflexivity].
rewrite get_var_set_clock. apply N.ltb_lt in Hri. exact (sr_get_var _ _ _ _ _ _ H Hri). }
assert (Gr : forall C, get_var rg (set_clock C t1) = get_var rg s1)
by (intros C; rewrite get_var_set_clock; exact (sr_get_var _ _ _ _ _ _ H Hrg)).
rewrite ev_if in He.
destruct (get_var rg s1) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm ri s1) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
destruct (wordSem.word_cmp cmp0 x y) as [[|]|] eqn:Ec; [| |injection He as <- <-; congruence].
- assert (Hlt : eval_lt (p1, s1) (If cmp0 rg ri p1 p2, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
destruct (IH (p1, s1) Hlt r s2 t1 He Hr H Hb1 ltac:(reached_body) ltac:(reached_table)) as (ck & t2 & Zt2 & E2 & P2). exists ck, t2. split; [lia|]. split; [|exact P2].
cbn [stack_remove.comp]. rewrite ev_if, Gr, Gi, Ec. exact E2.
- assert (Hlt : eval_lt (p2, s1) (If cmp0 rg ri p1 p2, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
destruct (IH (p2, s1) Hlt r s2 t1 He Hr H Hb2 ltac:(reached_body) ltac:(reached_table)) as (ck & t2 & Zt2 & E2 & P2). exists ck, t2. split; [lia|]. split; [|exact P2].
cbn [stack_remove.comp]. rewrite ev_if, Gr, Gi, Ec. exact E2.
Qed.

Lemma exact_loop p1 s1 r s2 t1 (IH : rec_price (Loop p1, s1)) :
evaluate (Loop p1, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
reg_bound (Loop p1) k = true -> @removable a blocked (Loop p1)=true -> valid_state s1 -> zero_run (Loop p1) r s2 t1.
Proof.
intros He Hr H Hb valid T; cbn [removable] in valid; repeat match goal with P:is_true (_ && _) |- _=> apply andb_prop in P as [? ?] | P:(_ && _)=true |- _=>apply andb_prop in P as [? ?] end. cbn [reg_bound] in Hb.
rewrite ev_loop in He. destruct (evaluate (p1, s1)) as [res s'] eqn:E1.
assert (Hres : res <> SOME Error)
by (intros ->; cbn [cont_loop exit_loop] in He; injection He as <- _; congruence).
assert (Hlt1 : eval_lt (p1, s1) (Loop p1, s1)) by (right; cbn [fst snd psize]; split; [reflexivity|lia]).
destruct (IH (p1, s1) Hlt1 res s' t1 E1 Hres H Hb ltac:(reached_body) ltac:(reached_table)) as (ck & t2 & Zt2 & E2 & P2). cbn [fst] in E2.
destruct (cont_loop res) eqn:Ecl.
- assert (Rel : state_rel jump off k s' t2)
by (destruct res as [[]|]; cbn [cont_loop] in Ecl; try discriminate Ecl; exact P2).
pose proof (sr_clock _ _ _ _ _ Rel) as Hct.
assert (Hnt : res <> SOME TimeOut) by (intros ->; discriminate Ecl).
destruct (clock s' =? 0) eqn:Ez.
+ injection He as <- <-. exists ck, (empty_env t2). split; [lia|]. split.
* cbn [stack_remove.comp]. rewrite ev_loop, E2, Ecl, Hct, Ez. reflexivity.
* exact (sr_ffi _ _ _ _ _ Rel).
+ apply N.eqb_neq in Ez. unfold STOP in He. pose proof (evaluate_clock _ _ _ _ E1) as Hc.
assert (Hlt2 : eval_lt (Loop p1, dec_clock s') (Loop p1, s1))
by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
destruct (IH (Loop p1, dec_clock s') Hlt2 r s2 (dec_clock t2) He Hr (state_rel_dec_clock _ _ _ _ _ Rel) Hb ltac:(reached_body) ltac:(reached_table))
as (ck' & t3 & Zt3 & E3 & P3).
exists (ck + ck'), t3. split; [lia|]. split; [|exact P3]. cbn [stack_remove.comp] in E3 |- *.
rewrite ev_loop, (add_clock_some _ _ _ ck ck' _ E2 Hnt), Ecl, clock_set_clock.
replace (clock t2 + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
unfold STOP. rewrite dec_clock_add2 by lia. exact E3.
- injection He as <- <-. exists ck, t2. split; [lia|]. split.
+ cbn [stack_remove.comp]. rewrite ev_loop, E2, Ecl. reflexivity.
+ apply cc_post_exit_loop; assumption.
Qed.

Lemma exact_jumplower r1 r2 dest s1 r s2 t1 (IH : rec_price (JumpLower r1 r2 dest, s1)) :
evaluate (JumpLower r1 r2 dest, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
reg_bound (JumpLower r1 r2 dest : prog a) k = true -> @removable a blocked (JumpLower r1 r2 dest)=true -> valid_state s1 -> zero_run (JumpLower r1 r2 dest) r s2 t1.
Proof.
intros He Hr H Hb valid T; cbn [removable] in valid; repeat match goal with P:is_true (_ && _) |- _=> apply andb_prop in P as [? ?] | P:(_ && _)=true |- _=>apply andb_prop in P as [? ?] end. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2]. apply N.ltb_lt in Hb1, Hb2.
rewrite ev_jumplower in He.
rewrite <- (sr_get_var _ _ _ _ _ _ H Hb1), <- (sr_get_var _ _ _ _ _ _ H Hb2) in He.
destruct (get_var r1 t1) as [[x|]|] eqn:E1; cbv beta iota in He; try (injection He as <- <-; congruence).
destruct (get_var r2 t1) as [[y|]|] eqn:E2; cbv beta iota in He; try (injection He as <- <-; congruence).
destruct (word_cmp Lower x y) eqn:Ecmp.
- destruct (find_code (inl dest) (regs s1) (code s1)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
pose proof (proj1 T dest prog0 Ef (proj1 (N.eqb_neq _ _) (proj1 (negb_true_iff _) valid))) as prog_ok.
destruct (find_code_lemma jump off k s1 t1 (inl dest) prog0 (conj H (conj Logic.I Ef)))
as [Ef' Hbp].
pose proof (sr_clock _ _ _ _ _ H) as Hct.
destruct (clock s1 =? 0) eqn:Ez.
+ injection He as <- <-. apply (with_zero _ _ _ _ (empty_env t1)).
* cbn [stack_remove.comp]. rewrite ev_jumplower, E1, E2. cbv beta iota. rewrite Ecmp, Ef', Hct, Ez. reflexivity.
* exact (sr_ffi _ _ _ _ _ H).
+ apply N.eqb_neq in Ez.
destruct (evaluate (prog0, dec_clock s1)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Ebad; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s1) (JumpLower r1 r2 dest, s1))
by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
destruct (IH (prog0, dec_clock s1) Hlt res s' (dec_clock t1) Ev Hr (state_rel_dec_clock _ _ _ _ _ H) Hbp ltac:(reached_body) ltac:(reached_table))
as (ck & t2 & Zt2 & E3 & P3). cbn [fst] in E3.
exists ck, t2. split; [lia|]. split; [|exact P3]. cbn [stack_remove.comp].
rewrite ev_jumplower. rewrite !get_var_set_clock, E1, E2. cbv beta iota. rewrite Ecmp.
rewrite regs_set_clock, code_set_clock, Ef', clock_set_clock.
replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. rewrite E3, Ebad. reflexivity.
- injection He as <- <-. apply (with_zero _ _ _ _ t1); [|exact H].
cbn [stack_remove.comp]. rewrite ev_jumplower, E1, E2. cbv beta iota. rewrite Ecmp. reflexivity.
Qed.

Lemma exact_rawcall dest s1 r s2 t1 (IH : rec_price (RawCall dest, s1)) :
evaluate (RawCall dest, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
@removable a blocked (RawCall dest)=true -> valid_state s1 -> zero_run (RawCall dest) r s2 t1.
Proof.
intros He Hr H valid T. cbn [removable] in valid; apply negb_true_iff,N.eqb_neq in valid. rewrite ev_rawcall_eq in He.
destruct (lookup dest (code s1)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct (proj1 (sr_code_rel _ _ _ _ _ H) _ _ El) as [Hbp El'].
destruct (dest_Seq prog0) as [[x body]|] eqn:Eds; [|injection He as <- <-; congruence].
assert (Ep : prog0 = Seq x body) by (destruct prog0; try discriminate Eds; injection Eds as -> ->; reflexivity).
subst prog0. pose proof (proj1 T _ _ El valid) as price; cbn [removable] in price; apply andb_prop in price as [_ price].
cbn [reg_bound] in Hbp. apply andb_true_iff in Hbp as [_ Hbb].
pose proof (sr_clock _ _ _ _ _ H) as Hct.
destruct (clock s1 =? 0) eqn:Ez.
- injection He as <- <-. apply (with_zero _ _ _ _ (empty_env t1)).
+ cbn [stack_remove.comp]. rewrite ev_rawcall_eq, El'. cbn [stack_remove.comp dest_Seq]. rewrite Hct, Ez. reflexivity.
+ exact (sr_ffi _ _ _ _ _ H).
- apply N.eqb_neq in Ez.
destruct (evaluate (body, dec_clock s1)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Ebad; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (body, dec_clock s1) (RawCall dest, s1))
by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
destruct (IH (body, dec_clock s1) Hlt res s' (dec_clock t1) Ev Hr (state_rel_dec_clock _ _ _ _ _ H) Hbb ltac:(reached_body) ltac:(reached_table))
as (ck & t2 & Zt2 & E3 & P3). cbn [fst] in E3.
exists ck, t2. split; [lia|]. split; [|exact P3]. cbn [stack_remove.comp].
rewrite ev_rawcall_eq, code_set_clock, El'. cbn [stack_remove.comp dest_Seq]. rewrite clock_set_clock.
replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. rewrite E3, Ebad. reflexivity.
Qed.

Definition ev_call_eq := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (@evaluate_def a c ffi_t))))))))))))))))))).
Ltac call_prefix Ef' :=
cbn [stack_remove.comp]; rewrite ev_call_eq; cbv beta iota;
rewrite regs_set_clock, code_set_clock, Ef'; cbv beta iota;
rewrite clock_set_clock.

Lemma exact_call ret dest h s1 r s2 t1 (IH : rec_price (Call ret dest h, s1)) :
evaluate (Call ret dest h, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
reg_bound (Call ret dest h) k = true -> @removable a blocked (Call ret dest h)=true -> valid_state s1 -> zero_run (Call ret dest h) r s2 t1.
Proof.
intros He Hr H Hb valid T; cbn [removable] in valid; repeat match goal with P:is_true (_ && _) |- _=> apply andb_prop in P as [? ?] | P:(_ && _)=true |- _=>apply andb_prop in P as [? ?] end. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hd Hrb].
assert (Hdest : match dest with inl _ => True | inr i => i < k end)
by (destruct dest; [exact Logic.I|apply N.ltb_lt; exact Hd]).
rewrite ev_call_eq in He. pose proof (sr_clock _ _ _ _ _ H) as Hct.
destruct ret as [[rh [lr [l1 l2]]]|].
2: {
destruct (find_code dest (regs s1) (code s1)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
assert (prog_ok : removable blocked prog0=true) by (apply (find_removable _ (regs s1) blocked dest prog0 (proj1 T)); assumption).
destruct (find_code_lemma jump off k s1 t1 dest prog0 (conj H (conj Hdest Ef)))
as [Ef' Hbp].
destruct (negb (bool_decide (h = NONE))) eqn:Eh; [injection He as <- <-; congruence|].
destruct (clock s1 =? 0) eqn:Ez.
- injection He as <- <-. apply (with_zero _ _ _ _ (empty_env t1)).
+ cbn [stack_remove.comp]. rewrite ev_call_eq. cbv beta iota. rewrite Ef'.
destruct h as [[hh [k1 k2]]|]; [|]; cbn [stack_remove.comp] in *.
all: rewrite ?Eh; cbv beta iota; rewrite ?Hct, ?Ez; try reflexivity.
all: exfalso; apply negb_false_iff, bool_decide_spec in Eh; discriminate Eh.
+ exact (sr_ffi _ _ _ _ _ H).
- apply N.eqb_neq in Ez.
destruct (evaluate (prog0, dec_clock s1)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Ebad; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s1) (Call NONE dest h, s1))
by (left; cbn [snd]; unfold dec_clock; rewrite clock_set_clock; lia).
destruct (IH (prog0, dec_clock s1) Hlt res s' (dec_clock t1) Ev Hr (state_rel_dec_clock _ _ _ _ _ H) Hbp ltac:(reached_body) ltac:(reached_table))
as (ck & t2 & Zt2 & E3 & P3). cbn [fst] in E3.
exists ck, t2. split; [lia|]. split; [|exact P3].
apply negb_false_iff, bool_decide_spec in Eh. subst h.
cbn [stack_remove.comp]. rewrite ev_call_eq. cbv beta iota.
rewrite regs_set_clock, code_set_clock, Ef'. cbv beta iota.
rewrite (proj2 (negb_false_iff _) (proj2 (bool_decide_spec _) eq_refl)).
rewrite clock_set_clock.
replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. rewrite E3, Ebad. reflexivity. }
apply andb_true_iff in Hrb as [Hrb Hhb]. apply andb_true_iff in Hrb as [Hrh Hlr]. apply N.ltb_lt in Hlr.
destruct (find_code dest (regs s1 \\ lr) (code s1)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
assert (prog_ok : removable blocked prog0=true) by (apply (find_removable _ (regs s1 \\ lr) blocked dest prog0 (proj1 T)); assumption).
destruct (find_code_lemma2 jump off k s1 t1 dest prog0 lr (conj H (conj Hdest Ef)))
as [Ef' Hbp].
destruct (clock s1 =? 0) eqn:Ez.
{ injection He as <- <-. apply (with_zero _ _ _ _ (empty_env t1)).
- cbn [stack_remove.comp]. rewrite ev_call_eq. cbv beta iota. rewrite Ef'. cbv beta iota. rewrite Hct, Ez. reflexivity.
- exact (sr_ffi _ _ _ _ _ H). }
apply N.eqb_neq in Ez.
set (Ys := dec_clock (set_var lr (Loc l1 l2) s1)) in He |- *.
set (Yt := dec_clock (set_var lr (Loc l1 l2) t1)).
assert (HY : state_rel jump off k Ys Yt)
by (apply state_rel_dec_clock, state_rel_set_var; split; [exact H|exact Hlr]).
destruct (evaluate (prog0, Ys)) as [res s'] eqn:Ev.
assert (Hres : res <> SOME Error) by (intros ->; cbv beta iota in He; injection He as <- _; congruence).
assert (HcY : clock Ys < clock s1) by (subst Ys; unfold dec_clock; rewrite clock_set_clock; cbn [clock set_var set_regs]; lia).
assert (Hlt : eval_lt (prog0, Ys) (Call (SOME (rh, (lr, (l1, l2)))) dest h, s1)) by (left; exact HcY).
destruct (IH (prog0, Ys) Hlt res s' Yt Ev Hres HY Hbp ltac:(reached_body) ltac:(reached_table)) as (ck & t2 & Zt2 & E2 & P2). cbn [fst] in E2.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcs'.
assert (Pre : forall ck0, dec_clock (set_var lr (Loc l1 l2) (set_clock (ck0 + clock t1) t1)) =
set_clock (ck0 + clock Yt) Yt) by (intros ck0; subst Yt; apply call_state; lia).
destruct res as [[x|x|n|n|w| |f|]|]; cbv beta iota in He.
-  
destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
cbn [cc_post] in P2.
assert (Hlt2 : eval_lt (rh, s') (Call (SOME (rh, (lr, (l1, l2)))) dest h, s1)) by (left; cbn [snd]; lia).
destruct (IH (rh, s') Hlt2 r s2 t2 He Hr P2 Hrh ltac:(reached_body) ltac:(reached_table)) as (ck' & t3 & Zt3 & E3 & P3).
exists (ck + ck'), t3. split; [lia|]. split; [|exact P3].
call_prefix Ef'. replace (ck + ck' + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, (add_clock_some _ _ _ ck ck' _ E2 ltac:(discriminate)). cbv beta iota.
rewrite Ex. cbn [negb]. rewrite N.add_comm. exact E3.
-  
destruct h as [[hh [k1 k2]]|].
+ destruct (bool_decide (x = Loc k1 k2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
cbn [cc_post] in P2. cbn [reg_bound] in Hhb.
assert (Hlt2 : eval_lt (hh, s') (Call (SOME (rh, (lr, (l1, l2)))) dest (SOME (hh, (k1, k2))), s1))
by (left; cbn [snd]; lia).
destruct (IH (hh, s') Hlt2 r s2 t2 He Hr P2 Hhb ltac:(reached_body) ltac:(reached_table)) as (ck' & t3 & Zt3 & E3 & P3).
exists (ck + ck'), t3. split; [lia|]. split; [|exact P3].
call_prefix Ef'. replace (ck + ck' + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, (add_clock_some _ _ _ ck ck' _ E2 ltac:(discriminate)). cbv beta iota.
rewrite Ex. cbn [negb]. rewrite N.add_comm. exact E3.
+ injection He as <- <-. exists ck, t2. split; [lia|]. split; [|exact P2].
call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, E2. reflexivity.
- injection He as <- <-; congruence.
- injection He as <- <-; congruence.
- injection He as <- <-. exists ck, t2. split; [lia|]. split; [|exact P2].
call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, E2. reflexivity.
- injection He as <- <-. exists ck, t2. split; [lia|]. split; [|exact P2].
call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, E2. reflexivity.
- injection He as <- <-. exists ck, t2. split; [lia|]. split; [|exact P2].
call_prefix Ef'. replace (ck + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, E2. reflexivity.
- congruence.
- injection He as <- <-; congruence.
Qed.


End Reach.
Theorem removal_simulation {a c F} blocked off k :
forall (x:prog a*state a c F) r u t, evaluate x=(r,u) -> r<>Some Error ->
state_rel false off k (snd x) t -> reg_bound (fst x) k=true ->
removable blocked (fst x)=true -> valid_state blocked (snd x) -> zero_run false off k (fst x) r u t.
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
change (rec_price blocked false off k (p,s)) in IH.
intros r u t E ok related regs eligible table; cbn [fst snd] in *.
destruct p; try discriminate eligible.
all: try solve [match goal with |- zero_run _ _ _ ?p _ _ _ => destruct (neutral_removal false off k p s t r u (neutral_translation off k p eq_refl) E ok related regs) as (v & run & post); eapply with_zero; eassumption end].
all: try solve [first [eapply exact_seq|eapply exact_if|eapply exact_loop|eapply exact_call|eapply exact_rawcall|eapply exact_jumplower]; eassumption].
all: try solve [destruct (tick_exact _ _ _ _ _ _ _ E related) as (v & run & post); eapply with_zero; eassumption].
all: try solve [destruct a0; destruct (shared_exact _ _ _ _ _ _ _ _ _ _ _ E ok related regs) as (v & run & post); eapply with_zero; eassumption].
Qed.
Theorem removal_entry {a c F} blocked off k start (s t:state a c F) fuel r u :
valid_state blocked s -> start<>blocked -> state_rel false off k s t ->
evaluate(Call None (inl start) None,set_clock fuel s)=(r,u) -> r<>Some Error ->
exists v, evaluate(Call None (inl start) None,set_clock fuel t)=(r,v) /\ ffi v=ffi u.
Proof.
intros table start_ok rel run ok.
assert (R : state_rel false off k (set_clock fuel s) (set_clock fuel t)).
{ unfold state_rel in *; cbn [set_clock] in *; stk_fields; tauto. }
assert (P : removable blocked (@Call a None (inl start) None)=true).
{ cbn [removable direct_outside]; rewrite (proj2 (N.eqb_neq _ _) start_ok); reflexivity. }
destruct (removal_simulation blocked off k (_,_) _ _ _ run ok R eq_refl P table) as (ck & v & -> & exec & post).
exists v; split; [exact exec|]. destruct r as [[]|]; try exact post; exact (sr_ffi _ _ _ _ _ post).
Qed.
End Qc6T.

Module QcgG.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.



Import stack_removeProof.
Import QbTU Qc6T.
Import lemmas fcp_defs.
Section Init.
Context {a:N} {c F:Type}.
Local Theorem IMP_code_rel : forall jump off k gen_gc max_heap start (code1 : list (N * prog a)) code2,
EVERY (fun '(n, p) => andb (reg_bound p k) (stack_num_stubs <=? n + 1)) code1 /\
code2 = fromAList (stack_remove.compile jump off gen_gc max_heap k start code1) ->
code_rel jump off k (fromAList code1) code2.
Proof.
intros jump off k gen_gc max_heap start code1 code2 [Hev ->]. split.
- intros n p Hl. rewrite sptree.lookup_fromAList in Hl |- *.
pose proof (ALOOKUP_In _ _ _ Hl) as Hin.
unfold is_true in Hev. rewrite EVERY_Forall, Forall_forall in Hev.
specialize (Hev _ Hin). cbv beta iota in Hev. apply andb_true_iff in Hev as [Hb Hs].
apply N.leb_le in Hs. unfold stack_num_stubs in Hs.
split; [exact Hb|]. unfold stack_remove.compile. rewrite ALOOKUP_APPEND, ALOOKUP_init_stubs by lia.
rewrite ALOOKUP_prog_comp, Hl. reflexivity.
- rewrite !sptree.domain_fromAList. unfold stack_remove.compile.
rewrite map_app, MAP_FST_prog_comp. apply set_ext; intros x.
unfold pred_set.UNION, pred_set.INSERT, pred_set.IN, pred_set.EMPTY.
unfold stack_remove.init_stubs. cbn [map fst app MEM].
unfold is_true. rewrite !orb_true_iff, !bool_decide_spec. tauto.
Qed.

Theorem remove_init_run blocked gen maxheap bitmaps data_sp k start (s:state a c F) off ds oracle fuel r u :
discharge_these false off gen maxheap k start oracle ds s -> propagate_these s bitmaps data_sp ->
removable_table blocked ds=true -> start<>blocked -> (forall i,FST (SND (oracle i))=[]) ->
evaluate(Call None (inl start) None,set_clock fuel (make_init_any gen maxheap bitmaps data_sp oracle false off k (fromAList ds) s))=(r,u) ->
r<>Some Error -> exists v,evaluate(Call None (inl 0) None,set_clock (fuel+1) s)=(r,v) /\ ffi v=ffi u.
Proof.
intros (Hev & Horc & Hco & Hcode & Hk8 & H1 & Hfsr & Hus & Hust & Hua & Hmh)
(Hg & ptr2 & ptr3 & ptr4 & bmp & R2 & R3 & R4 & M0 & M1 & M2 & M3 & M4 & Hcbb & Hle & Ha2 & Ha4 & Hab & HL & Hmem)
priced allowed empty run ok.
assert (pre:init_pre gen maxheap bitmaps data_sp k start s).
{ split; [rewrite Hcode,sptree.lookup_fromAList; reflexivity|]. split; [|exact Hmh].
exists ptr2,ptr3,ptr4,bmp. do 21 (split; [assumption|]).
replace (ptr4-ptr2)%w with (-n2w 1*ptr2+ptr4)%w by stack_removeProof.wring; exact Hmem. }
assert (rel : code_rel false off k (fromAList ds) (code s)) by (apply (IMP_code_rel false off k gen maxheap start ds (code s)); auto).
assert (err : lookup stack_remove.stack_err_lab (code s)=Some (stack_remove.halt_inst (n2w 2))) by (rewrite Hcode,sptree.lookup_fromAList; reflexivity).
pose proof (evaluate_init_code gen maxheap bitmaps data_sp k start s false off oracle (fromAList ds)
(conj pre (conj Hco (conj Horc (conj err rel))))) as sim.
destruct (evaluate(stack_remove.init_code gen maxheap k,s)) as [[z|] t] eqn:Ei; [contradiction|].
destruct sim as (x & X & initial & obs). unfold make_init_any in run; rewrite X in run.
assert (table : valid_state blocked x).
{ unfold make_init_opt in X; rewrite Ei in X; destruct (classical_dec _); [|discriminate].
injection X as <-. split; [apply reflected_table,priced|exact empty]. }
destruct (removal_entry blocked off k start x t fuel r u table allowed initial run ok) as (v & E & trace).
exists v; split; [|exact trace].
destruct pre as [label _]. rewrite stack_removeProof.ev_call_eq. cbn [find_code].
change (code (set_clock (fuel+1) s)) with (code s); rewrite label.
cbn [negb]; rewrite (proj2 (bool_decide_spec (@None (prog a*(N*N))=None)) eq_refl); cbn [negb].
change (clock (set_clock (fuel+1) s)) with (fuel+1).
replace (fuel+1=?0) with false by (symmetry; apply N.eqb_neq; lia).
replace (dec_clock (set_clock (fuel+1) s)) with (set_clock fuel s) by (unfold dec_clock; rewrite clock_set_clock,set_clock_set_clock,N.add_sub; reflexivity).
assert (init : evaluate(stack_remove.init_code gen maxheap k,set_clock fuel s)=(None,set_clock fuel t)).
{ eapply evaluate_clock_neutral; split; [exact Ei|apply clock_neutral_init_code]. }
rewrite (ev_seq_none _ _ _ _ init),E.
pose proof (bad_fun_return_call (set_clock fuel t) (inl start)) as B; rewrite E in B; cbn [fst] in B; rewrite B; reflexivity.
Qed.
End Init.
End QcgG.

Module QcgH.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.


Import stack_names.
Import stack_namesProof.
Lemma names_prog_eta {a} f : @stack_names.prog_comp a N f = fun '(x,y)=>(x,stack_names.comp f y).
Proof. reflexivity. Qed.
Lemma names_init_inverse {a c F} f ds oracle (s:state a c F) :
BIJ (find_name f) UNIV UNIV -> code s=fromAList (stack_names.compile f ds) ->
compile_oracle s=(I ## (stack_names.compile f ## I)) ∘ oracle ->
rename_state (stackSem.compile s) f (make_init f (fromAList ds) oracle s)=s.
Proof.
intros HB Hc Ho.
unfold make_init, rename_state.
apply state_ext; cbn [regs fp_regs store stack stack_space memory mdomain sh_mdomain bitmaps compile
compile_oracle code_buffer data_buffer gc_fun use_stack use_store use_alloc clock code
ffi ffi_save_regs be set_ffi_save_regs set_compile_oracle set_compile set_regs set_code];
try reflexivity.
- apply MAP_KEYS_BIJ_LINV, HB.
- symmetry; exact Ho.
- rewrite Hc. apply sptree.spt_eq_thm; [split; apply sptree.wf_fromAList|]. intros n.
rewrite lookup_rename_code, !sptree.lookup_fromAList.
unfold stack_names.compile; rewrite names_prog_eta, ALOOKUP_MAP_2. reflexivity.
- rewrite <- IMAGE_COMPOSE.
replace (find_name f ∘ LINV (find_name f) UNIV) with (fun x : N => x); [apply IMAGE_ID|].
apply functional_extensionality; intro x; symmetry; apply (BIJ_LINV_INV _ _ _ HB); exact Logic.I.
Qed.
Theorem names_entry {a c F} f ds oracle (s:state a c F) start fuel r u :
BIJ (find_name f) UNIV UNIV -> code s=fromAList (stack_names.compile f ds) ->
compile_oracle s=(I ## (stack_names.compile f ## I)) ∘ oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None (inl start) None,set_clock fuel (make_init f (fromAList ds) oracle s))=(r,u) ->
exists v,evaluate(Call None (inl start) None,set_clock fuel s)=(r,v) /\ ffi v=ffi u.
Proof.
intros HB Hc Ho alloc store stack run. set (m:=make_init f (fromAList ds) oracle s) in *.
pose proof (stack_namesProof.comp_correct f (stackSem.compile s) _ _ _ _ (conj run (conj HB (conj alloc (conj store (conj stack eq_refl)))))) as exec.
exists (rename_state (stackSem.compile s) f u); split; [|reflexivity].
rewrite rename_state_with_clock in exec. unfold m in exec; rewrite (names_init_inverse _ _ _ _ HB Hc Ho) in exec; exact exec.
Qed.
End QcgH.

Module QaGA.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import QcgF QcgG QcgH.


Definition guest_names := stack_to_lab.reg_names (backend.stack_conf baselineBackendConfig).
Definition guest_gen := stack_to_lab.is_gen_gc (data_to_word.gc_kind (backend.data_conf baselineBackendConfig)).
Definition guest_heap_limit := 2*data_to_word.max_heap_limit 64 (backend.data_conf baselineBackendConfig)-1.
Definition guest_frame_reg := asm.reg_count ac-(LENGTH (asm.avoid_regs ac)+3).
Theorem renamed_guest_run {c F} (s:state 64 c F) oracle rename_oracle bm space fuel r u :
let removed := stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) rename_oracle s in
let before := make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) removed in
discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList StackNames.renamed ->
compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None (inl bvl_to_bvi.InitGlobals_location) None,set_clock fuel before)=(r,u) -> r<>Some Error ->
exists v,evaluate(Call None (inl 0) None,set_clock (fuel+1) s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct (remove_init_run 6 guest_gen guest_heap_limit bm space guest_frame_reg bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac) StackAllocation.allocated oracle fuel r u discharge propagate reachable_removal_fragment ltac:(discriminate) empty run ok)
as (v & exec & trace).
rewrite <-StackNames.renamed_eq in code_ok.
destruct (names_entry guest_names StackRemoval.removed rename_oracle s 0 (fuel+1) r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec) as (w & named & events).
exists w; split; [exact named|now rewrite events].
Qed.
End QaGA.

Module Qbxv.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import stack_alloc.
Import stack_allocProof.

Definition allocation_entries {a} (ds:list(N*prog a)) :=
List.forallb (fun np=>negb (fst np =? gc_stub_location) && alloc_arg (snd np)) ds.
Lemma allocation_entries_sound {a} (ds:list(N*prog a)) : allocation_entries ds=true ->
forall k p, ALOOKUP ds k=Some p -> k<>gc_stub_location /\ alloc_arg p.
Proof.
intros H k p L. apply ALOOKUP_In in L. unfold allocation_entries in H.
apply List.forallb_forall with (x:=(k,p)) in H; [|exact L].
apply andb_prop in H as [N P]. split;[apply N.eqb_neq,negb_true_iff,N|exact P].
Qed.
Example guest_allocation_entries : allocation_entries RawCalls.rawCalls=true.
Proof. vm_compute. reflexivity. Qed.
End Qbxv.

Module AllocationInit.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import stack_alloc.
Import stack_allocProof.
Section AllocationInit.
Context {a:N} {c F:Type}.
Lemma allocation_reconstruct conf ds oracle (s:stackSem.state a c F) :
let raw := make_init conf (fromAList ds) oracle s in
use_store s -> use_stack s -> ~use_alloc s ->
code s=fromAList(stack_alloc.compile conf ds) ->
compile_oracle s=(I ## (MAP stack_alloc.prog_comp ## I)) ∘ oracle ->
tr (stackSem.compile s) (gc_fun s) conf (regs raw) raw=s.
Proof.
intros raw store stack alloc cod orac. apply Bool.not_true_iff_false in alloc.
assert (E : fromAList (stack_alloc.compile conf (toAList (fromAList ds))) =
fromAList (stack_alloc.compile conf ds)).
{ apply sptree.spt_eq_thm; [split;apply wf_fromAList|]. intros k.
rewrite !lookup_fromAList. unfold stack_alloc.compile. rewrite !ALOOKUP_APPEND.
destruct (ALOOKUP (stubs conf) k); [reflexivity|].
rewrite !prog_comp_lambda,!ALOOKUP_MAP_2,ALOOKUP_toAList,lookup_fromAList. reflexivity. }
unfold raw,tr,frame,make_init. apply state_ext;cbn; try reflexivity; symmetry; assumption || (rewrite cod; symmetry;exact E).
Qed.
Lemma allocation_invariant conf ds oracle (s:stackSem.state a c F) :
(forall k p,ALOOKUP ds k=Some p -> k<>gc_stub_location /\ alloc_arg p) ->
(forall i,FST(SND(oracle i))=[]) ->
LST s -> LBD s -> CI (stackSem.compile s) conf (make_init conf (fromAList ds) oracle s).
Proof.
intros entries empty len bitmap. unfold CI. repeat match goal with |- _ /\ _=>split end; try reflexivity;try assumption.
- intros k p L. apply entries. rewrite <-lookup_fromAList. exact L.
- intros i k p M. change (is_true (MEM (k,p) (FST(SND(oracle i))))) in M. rewrite empty in M. discriminate.
Qed.
End AllocationInit.
End AllocationInit.

Module Qbxw.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import stack_alloc.
Import stack_allocProof.
Section BitmapInit.
Context {a:N} {c ffi_t:Type}.
Lemma initialized_alloc_bound gen mh bm dsp co jp off sp cd (s si : stackSem.state a c ffi_t) :
stack_removeProof.make_init_opt gen mh bm dsp co jp off sp cd s = SOME si ->
LENGTH (bitmaps si) + LENGTH (wordSem.buffer_buffer (data_buffer si)) + wordSem.space_left (data_buffer si) < dimword a - 1.
Proof.
unfold stack_removeProof.make_init_opt.
destruct (evaluate _) as [[r|] st] eqn:E; [discriminate|].
destruct (classical_dec _) as [Hprop|Hprop]; [|discriminate].
intros Hsi. injection Hsi as <-.
unfold stack_removeProof.init_prop in Hprop. destruct Hprop as (curr & other & bp & len & Hprop).
cbn [stack_removeProof.init_reduce bitmaps data_buffer wordSem.buffer_buffer wordSem.space_left] in *.
assert (Hlen : LENGTH bm + dsp + 1 < dimword a) by tauto.
change (LENGTH bm + 0 + dsp < dimword a - 1). lia.
Qed.


Lemma initialized_bitmap_bound jp off gen mh sp start co ds (s:stackSem.state a c ffi_t) bm dsp :
stack_removeProof.discharge_these jp off gen mh sp start co ds s ->
stack_removeProof.propagate_these s bm dsp ->
LBD (stack_removeProof.make_init_any gen mh bm dsp co jp off sp (fromAList ds) s).
Proof.
intros D P. destruct (stack_removeProof.make_init_semantics jp off gen mh sp start co ds s bm dsp (conj D P))
as (v & E & _). unfold stack_removeProof.make_init_any. rewrite E. apply (initialized_alloc_bound _ _ _ _ _ _ _ _ _ _ _ E).
Qed.
End BitmapInit.
End Qbxw.

Module QaMW.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaC5.

Import QaEb.
Import QaMg QaEP Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiO QaGz.



Import FrontendWords.
Import QaPu QbgQ.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import QaZ7 Qbn9.



Import QbqV QbqW.

Import stackSem.
Import Qbug Qbuh Qboa ExactAllocation.

Import Qbxu QaGA Qbxv AllocationInit Qbxw.



Local Opaque StackNames.renamed StackAllocation.allocated StackRemoval.removed RawCalls.rawCalls Stack.stackResult WordPipeline.optimized.
Definition guest_data_conf := backend.data_conf baselineBackendConfig.
Definition guest_raw_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList (snd(snd(snd Stack.stackResult)))) co s.
End QaMW.

Module Qavr.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Section FlatPricing.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

 
Definition flat_price (budget : N) (x : prog a * stackSem.state a c ffi_t) : Prop :=
forall (t : bool) r s2 n l cs bs t1,
evaluate x = (r, s2) -> r <> SOME Error -> state_rel (snd x) t1 ->
call_args (fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
code_installed (pc t1) (append (FST (flatten t (fst x) n l cs bs))) (labSem.code t1) ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) (cs ++ bs ++ [0]) ->
exists ck t2, ck <= budget /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\
fc_post r s2 t1 t2 ck (append (FST (flatten t (fst x) n l cs bs))) n cs bs.

Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.


Lemma flat_Skip s : flat_price 0 (Skip, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
exists 0, t1. split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. cbn [fc_post halt_view OPTION_MAP]. post_split;
try reflexivity; try apply isPREFIX_REFL.
- intros ck1; rewrite N.add_0_r; reflexivity.
- split; [|exact Hs]. cbn [flatten FST fst]. rewrite append_List. cbn. lia.
Qed.

Lemma flat_Halt v s : flat_price 1 (stackLang.Halt v, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var v s) as [w|] eqn:Ev; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split.
cbn [call_args] in Hca. apply bool_decide_spec in Hca. subst v.
exists 1, (labSem.set_clock (labSem.clock t1 + 1) t1). split; [lia|]. split; [intros _; pose proof (sr_clock _ _ Hs); change (clock s <= labSem.clock t1+1); lia|]. cbn [fc_post halt_view].
split.
- rewrite (lev_halt _ (n2w 0) [] 0); [|cbn; lia|eassumption].
cbn [labSem.regs labSem.set_clock ptr_reg]. unfold get_var in Ev. rewrite (sr_regs _ _ _ _ Hs Ev).
destruct w as [w|]; cbn [halt_word_view]; [destruct (bool_decide _)|]; reflexivity.
- sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
Qed.

Lemma flat_Inst i s : flat_price 1 (stackLang.Inst i, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (inst i s) as [s'|] eqn:Ei; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split.
pose proof (inst_correct i s s' t1 (conj Ei Hs)) as Hs'.
pose proof (sr_failed _ _ Hs') as Hf.
pose proof (asm_inst_consts i t1) as (Ip & Icd & Ick & Iffi & _ & _ & _ & _ & Iptr & Ilen & Iptr2 & Ilen2 & Ilink).
exists 1, (inc_pc (asm_inst i t1)). split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. cbn [fc_post halt_view OPTION_MAP]. post_split.
- intros ck1. rewrite (lev_inst _ i [] 0); [|cbn; lia|eassumption].
rewrite asm_inst_with_clock. cbn [failed labSem.set_clock]. rewrite Hf.
rewrite linc_pc_clock. f_equal. cbn [inc_pc set_pc labSem.set_clock labSem.clock]. rewrite Ick.
f_equal; lia.
- exact Ilen.
- exact Iptr.
- exact Ilen2.
- exact Iptr2.
- exact Ilink.
- cbn [inc_pc set_pc labSem.code]. rewrite Icd. apply isPREFIX_REFL.
- split.
+ cbn [inc_pc set_pc pc]. rewrite Ip. cbn. lia.
+ sr_destruct Hs'. sr_split; try assumption.
Qed.




Lemma flat_Continue k s : flat_price 0 (stackLang.Continue k, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
fl_norm Hci.
exists 0, t1. split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post. cbn [halt_view OPTION_MAP result_view].
post_split; try reflexivity; try apply isPREFIX_REFL.
- intros ck1. rewrite N.add_0_r. reflexivity.
- split; [exact Hs|exact Hci].
Qed.

Lemma flat_LocValue r0 l1 l2 s : flat_price 1 (stackLang.LocValue r0 l1 l2, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (classical_dec _) as [Hlc|]; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split.
destruct (loc_check_IMP_loc_to_pc s t1 l1 l2 (conj Hlc Hs)) as [v Hv].
exists 1, (inc_pc (upd_reg r0 (Loc l1 l2) t1)). split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post. cbn [halt_view OPTION_MAP].
post_split; try reflexivity; try apply isPREFIX_REFL.
- intros ck1. rewrite (lev_locvalue _ r0 l1 l2 (n2w 0) [] 0); [|cbn; lia|eassumption].
cbn [labSem.code labSem.set_clock]. rewrite Hv, lupd_reg_clock, linc_pc_clock. f_equal. cbn. f_equal. lia.
- split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs.
Qed.

Lemma flat_CodeBufferWrite r1 r2 s : flat_price 1 (CodeBufferWrite r1 r2, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
destruct (FLOOKUP (regs s) r1) as [[w1|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) r2) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
destruct (buffer_write (code_buffer s) w1 (w2w w2)) as [cb|] eqn:Eb; injection He as <- <-; [|congruence].
fl_norm Hci. ci_split.
pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
exists 1, (inc_pc (labSem.set_code_buffer cb t1)). split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post. cbn [halt_view OPTION_MAP].
post_split; try reflexivity; try apply isPREFIX_REFL.
- intros ck1. rewrite (lev_cbw _ r1 r2 [] 0); [|cbn; lia|eassumption].
cbn [labSem.regs labSem.set_clock labSem.code_buffer]. rewrite R1, R2.
replace (labSem.code_buffer t1) with (code_buffer s) by (sr_destruct Hs; exact Hcb).
rewrite Eb, lset_cb_clock, linc_pc_clock. f_equal. cbn. f_equal. lia.
- split; [cbn; lia|]. sr_destruct Hs. sr_split; try assumption; reflexivity.
Qed.

Lemma priced_jump_post s t1 r lines n0 cs bs L1 L2 :
state_rel s t1 ->
OPTION_MAP (fun w => result_view w n0 cs bs) r = SOME (Vloc L1 L2) -> halt_view r = NONE ->
(forall K, K <> 0 -> labSem.evaluate (labSem.set_clock K t1) =
match loc_to_pc L1 L2 (labSem.code t1) with
| NONE => (targetSem.Error, labSem.set_clock K t1)
| SOME p => labSem.evaluate (upd_pc p (labSem.dec_clock (labSem.set_clock K t1)))
end) ->
exists ck t2, ck <= 1 /\ (halt_view r <> None -> clock s <= labSem.clock t2) /\ fc_post r s t1 t2 ck lines n0 cs bs.
Proof.
intros Hs Hv Hh Hstep. unfold fc_post. rewrite Hh, Hv.
destruct (loc_to_pc L1 L2 (labSem.code t1)) as [p|] eqn:El.
- exists 1, (upd_pc p t1). split; [lia|]. split; [congruence|]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1. rewrite Hstep by lia. rewrite lupd_pc_clock. f_equal. cbn. f_equal. lia.
+ split; [intros n1 Hn1; exact (sr_code_loc _ _ _ Hs Hn1)|].
intros w Hw. cbn [upd_pc set_pc labSem.code pc] in Hw |- *. rewrite El in Hw. injection Hw as <-.
split; [reflexivity|apply state_rel_with_pc, Hs].
- exists 1, (labSem.set_clock (labSem.clock t1 + 1) t1). split; [lia|]. split; [congruence|]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ split; [intros n1 Hn1; exact (sr_code_loc _ _ _ Hs Hn1)|].
intros w Hw. cbn [labSem.code labSem.set_clock] in Hw. rewrite El in Hw. discriminate.
Qed.

Lemma flat_Return n0 s : flat_price 1 (Return n0, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var n0 s) as [[w|l1 l2]|] eqn:Ev; injection He as <- <-; try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Er.
apply (priced_jump_post _ _ _ _ _ _ _ l1 l2 Hs); [reflexivity|reflexivity|].
intros K HK. rewrite (lev_jumpreg _ n0 [] 0); [|exact HK|eassumption]. cbn [labSem.regs labSem.set_clock].
rewrite Er. reflexivity.
Qed.

Lemma flat_Raise n0 s : flat_price 1 (Raise n0, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var n0 s) as [[w|l1 l2]|] eqn:Ev; injection He as <- <-; try congruence.
fl_norm Hci. ci_split. unfold get_var in Ev. pose proof (sr_regs _ _ _ _ Hs Ev) as Er.
apply (priced_jump_post _ _ _ _ _ _ _ l1 l2 Hs); [reflexivity|reflexivity|].
intros K HK. rewrite (lev_jumpreg _ n0 [] 0); [|exact HK|eassumption]. cbn [labSem.regs labSem.set_clock].
rewrite Er. reflexivity.
Qed.

Lemma flat_Break k s : flat_price 1 (stackLang.Break k, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. injection He as <- <-.
fl_norm Hci. ci_split.
apply (priced_jump_post _ _ _ _ _ _ _ n (find_lab k bs) Hs); [reflexivity|reflexivity|].
intros K HK. rewrite (lev_jump _ n (find_lab k bs) (n2w 0) [] 0); [|exact HK|eassumption].
reflexivity.
Qed.




Definition branch_cost (x y : prog a) (left right : N) :=
N.max left right + if is_Skip x then (if is_Skip y then 0 else 1)
else (if is_Skip y then 1 else 2).







Lemma flat_FFI idx ptr len ptr2 len2 ret s : flat_price 2 (FFI idx ptr len ptr2 len2 ret, s).
Proof.
fc_intro. pose proof (evaluate_clock _ _ _ _ He) as spent. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
cbn [call_args] in Hca. repeat (apply Bool.andb_true_iff in Hca as [Hca ?]).
repeat match goal with H : bool_decide (_ = _) = true |- _ => apply bool_decide_spec in H; subst end.
pose proof Hs as Hs'. sr_destruct Hs'.
destruct (FLOOKUP (regs s) (len_reg t1)) as [[w|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) (ptr_reg t1)) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) (len2_reg t1)) as [[w3|]|] eqn:E3; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) (ptr2_reg t1)) as [[w4|]|] eqn:E4; try (injection He as <- <-; congruence).
destruct (read_bytearray w2 (w2n w) (mem_load_byte_aux (memory s) (mdomain s) (be s))) as [bytes|] eqn:B1;
[|injection He as <- <-; congruence].
destruct (read_bytearray w4 (w2n w3) (mem_load_byte_aux (memory s) (mdomain s) (be s))) as [bytes2|] eqn:B2;
[|injection He as <- <-; congruence].
fl_norm Hci. ci_split.
match goal with Hl : loc_to_pc n l (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
set (ta := inc_pc (upd_reg (link_reg t1) (Loc n l) t1)).
assert (Hst1 : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1 + K) ta)).
{ intros K. rewrite (lev_locvalue _ (link_reg t1) n l (n2w 0) [] 0); [|cbn; lia|eassumption].
cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
f_equal. f_equal. lia. }
assert (Rta : forall k, k <> link_reg t1 -> labSem.regs ta k = labSem.regs t1 k).
{ intros k Hk. subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs].
rewrite APPLY_UPDATE_THM. destruct (decide (link_reg t1 = k)); [congruence|reflexivity]. }
assert (Hlink : labSem.regs ta (link_reg t1) = Loc n l).
{ subst ta. cbn [inc_pc set_pc upd_reg labSem.set_regs labSem.regs]. rewrite APPLY_UPDATE_THM.
destruct (decide (link_reg t1 = link_reg t1)); [reflexivity|congruence]. }
assert (Hstep2 : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) ta) =
match call_FFI (ffi s) (ExtCall idx) bytes bytes2 with
| FFI_final outcome => (targetSem.Halt (FFI_outcome outcome), labSem.set_clock (labSem.clock t1 + 1 + K) ta)
| FFI_return new_ffi new_bytes =>
labSem.evaluate (labSem.mk_state
(fun a0 => targetSem.get_reg_value (io_regs t1 0 (ExtCall idx) a0) (labSem.regs ta a0) Word)
(fun n => io_fp_regs t1 0 n)
(write_bytearray w4 new_bytes (memory s) (mdomain s) (be s))
(mdomain s) (shared_mem_domain t1) (pc t1 + 1 + 1) (be s) new_ffi
(shift_seq 1 (io_regs t1)) (cc_regs t1) (shift_seq 1 (io_fp_regs t1)) (cc_fp_regs t1)
(labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
(labSem.clock t1 + K) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
(link_reg t1))
end).
{ intros K. rewrite (lev_callffi _ idx (n2w 0) [] 0); [|cbn; lia|subst ta; cbn; eassumption].
cbn [labSem.regs labSem.set_clock len_reg ptr_reg len2_reg ptr2_reg link_reg].
change (len_reg ta) with (len_reg t1). change (ptr_reg ta) with (ptr_reg t1).
change (len2_reg ta) with (len2_reg t1). change (ptr2_reg ta) with (ptr2_reg t1).
change (link_reg ta) with (link_reg t1).
rewrite (Rta _ (not_eq_sym Hl1)), (Rta _ (not_eq_sym Hl2)), (Rta _ (not_eq_sym Hl3)), (Rta _ (not_eq_sym Hl4)), Hlink.
rewrite (sr_regs _ _ _ _ Hs E1), (sr_regs _ _ _ _ Hs E2), (sr_regs _ _ _ _ Hs E3), (sr_regs _ _ _ _ Hs E4).
change (mem (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (mem t1).
change (mem_domain (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (mem_domain t1).
change (labSem.be (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (labSem.be t1).
change (labSem.code (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (labSem.code t1).
change (labSem.ffi (labSem.set_clock (labSem.clock t1 + 1 + K) ta)) with (labSem.ffi t1).
rewrite Hmem, Hmd, Hbe, Hffi, B1, B2, Hll.
destruct (call_FFI (ffi s) (ExtCall idx) bytes bytes2); [|reflexivity].
apply (f_equal labSem.evaluate). apply state_eq_intro.
all: try (cbn [labSem.clock labSem.set_clock]; lia).
all: reflexivity. }
destruct (call_FFI (ffi s) (ExtCall idx) bytes bytes2) as [new_ffi new_bytes|outcome] eqn:Ecf;
injection He as <- <-.
- set (t2 := labSem.mk_state
(fun a0 => targetSem.get_reg_value (io_regs t1 0 (ExtCall idx) a0) (labSem.regs ta a0) Word)
(fun n => io_fp_regs t1 0 n)
(write_bytearray w4 new_bytes (memory s) (mdomain s) (be s))
(mdomain s) (shared_mem_domain t1) (pc t1 + 1 + 1) (be s) new_ffi
(shift_seq 1 (io_regs t1)) (cc_regs t1) (shift_seq 1 (io_fp_regs t1)) (cc_fp_regs t1)
(labSem.code t1) (labSem.compile t1) (labSem.compile_oracle t1) (labSem.code_buffer t1)
(labSem.clock t1) (failed t1) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1)
(link_reg t1)).
exists (1 + 1), t2. split; [lia|]. split; [intros bad; contradiction bad; reflexivity|]. cbn [fc_post halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1. replace (labSem.clock t1 + (1 + 1) + ck1) with (labSem.clock t1 + 1 + (1 + ck1)) by lia.
rewrite Hst1. replace (labSem.clock t1 + (1 + ck1)) with (labSem.clock t1 + 1 + ck1) by lia.
rewrite Hstep2. reflexivity.
+ split; [cbn; lia|].
subst t2. unfold state_rel. lab_cbn. stk_fields.
refine (conj _ (conj _ (conj eq_refl (conj eq_refl (conj Hsmd (conj eq_refl (conj eq_refl (conj Hclk
(conj Hcode (conj Hdom (conj Hsok (conj Hfail (conj Hl1 (conj Hl2 (conj Hl3 (conj Hl4 (conj Hlsr
(conj _ (conj Hcc (conj Hal (conj Hsal (conj Hcb (conj Hcomp (conj Hco (conj Hcos (conj Hus
(conj Hust (conj Hua Hgd)))))))))))))))))))))))))))).
* intros k v Hk. rewrite FLOOKUP_DRESTRICT in Hk. destruct (classical_dec _) as [Hin|]; [|discriminate].
rewrite (Hio k (ExtCall idx) 0 Hin). cbn [targetSem.get_reg_value].
rewrite Rta by (intros ->; exact (Hlsr Hin)). exact (Hregs k v Hk).
* intros k v Hk. discriminate Hk.
* intros k i n0 Hk. unfold shift_seq. exact (Hio k i (n0 + 1) Hk).
- exists (1 + 1), (labSem.set_clock (labSem.clock t1 + 1 + 0) ta). split; [lia|]. split; [intros _; cbn [labSem.clock labSem.set_clock]; lia|]. cbn [fc_post halt_view].
split.
+ replace (labSem.clock t1 + (1 + 1)) with (labSem.clock t1 + 1 + (1 + 0)) by lia.
rewrite Hst1. replace (labSem.clock t1 + (1 + 0)) with (labSem.clock t1 + 1 + 0) by lia.
rewrite Hstep2. reflexivity.
+ subst ta. cbn. exact Hffi.
Qed.

 
Fixpoint block_price (p : prog a) : option N :=
match p with
| Skip | stackLang.Continue _ | ShMemOp _ _ _ => Some 0
| stackLang.Halt _ | stackLang.Inst _ | Tick | Return _ | Raise _ | stackLang.Break _
| stackLang.LocValue _ _ _ | CodeBufferWrite _ _ => Some 1
| FFI _ _ _ _ _ _ => Some 2
| Seq x y => match block_price x,block_price y with
| Some m,Some b => Some (m+b) | _,_ => None end
| If _ _ _ x y => match block_price x,block_price y with
| Some m,Some b => Some (branch_cost x y m b) | _,_ => None end
| _ => None end.






Lemma priced_tail_post budget res s' t1 t1' ck0 (L L' : list (line a)) n cs bs n' cs' bs' :
bad_fun_return res = false ->
(forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck0 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')) ->
len_reg t1' = len_reg t1 -> ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 ->
ptr2_reg t1' = ptr2_reg t1 -> link_reg t1' = link_reg t1 ->
isPREFIX (labSem.code t1) (labSem.code t1') ->
(exists ck t2, ck <= budget /\ (halt_view res <> None -> clock s' <= labSem.clock t2) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->
exists ck t2, ck <= ck0 + budget /\ (halt_view res <> None -> clock s' <= labSem.clock t2) /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
intros Hb Hstep E1 E2 E3 E4 E5 Hpre (ck & t2 & bound & remain & Hp).
destruct res as [x|]; [|discriminate Hb].
assert (Hv : forall nn cc bb, result_view x nn cc bb = result_view x n' cs' bs')
by (destruct x; try discriminate Hb; reflexivity).
exists (ck0 + ck), t2. split; [lia|]. split; [exact remain|]. unfold fc_post in *. destruct (halt_view (SOME x)) as [res|].
- destruct Hp as [Hev Hffi]. split; [|exact Hffi].
replace (labSem.clock t1 + (ck0 + ck)) with (labSem.clock t1 + ck0 + ck) by lia.
rewrite Hstep. exact Hev.
- cbn [OPTION_MAP] in *. rewrite Hv. destruct Hp as (Hev & F1 & F2 & F3 & F4 & F5 & Hpre' & Hm).
post_split; try congruence; try exact Hm.
+ intros ck1. replace (labSem.clock t1 + (ck0 + ck) + ck1) with (labSem.clock t1 + ck0 + (ck + ck1)) by lia.
rewrite Hstep, N.add_assoc. apply Hev.
+ exact (isPREFIX_trans' _ _ _ Hpre Hpre').
Qed.



















Definition return_overhead (handler : option (prog a*(N*N))) normal exceptional :=
match handler with None => normal | Some _ => N.max (normal+1) exceptional end.









End FlatPricing.
End Qavr.

Module QavO.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr.
Definition join_prices (f:N->N->N) (x y:option N) :=
match x,y with Some b,Some d=>Some(f b d)|_,_=>None end.
Fixpoint segment {a} (p:prog a) : option N :=
match p with
| Seq x y=>join_prices N.add (segment x) (segment y)
| If _ _ _ x y=>join_prices (branch_cost x y) (segment x) (segment y)
| Loop x=>segment x
| Call None _ None | RawCall _=>Some 0
| Call None _ (Some _)=>None
| JumpLower _ _ _=>Some 1
| Call (Some(q,_)) _ h=>join_prices (fun b d=>1+return_overhead h b d) (segment q)
(match h with Some(x,_)=>segment x | None=>Some 0 end)
| _=>block_price p end.
End QavO.

Module QaEQ.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Definition allowance rate base p s := base+rate*(clock s-clock (snd (evaluate(p,s)))).
Definition priced rate base p s := flat_price (allowance rate base p s) (p,s).


Lemma split_spent (R hi mid lo:N) : lo<=mid -> mid<=hi -> R*(hi-lo)=R*(hi-mid)+R*(mid-lo).
Proof. intros; rewrite <-N.mul_add_distr_l; f_equal; lia. Qed.






End AmortizedFlatten.
End QaEQ.

Module QaFk.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma paid_call R s (u : stackSem.state a c ffi_t) :
clock u <= clock (dec_clock s) -> clock s <> 0 ->
R + R * (clock (dec_clock s) - clock u) = R * (clock s - clock u).
Proof.
change (clock u <= clock s - 1 -> clock s <> 0 -> R + R*(clock s-1-clock u)=R*(clock s-clock u)). intros. rewrite <- (N.mul_1_r R) at 1.
rewrite <- N.mul_add_distr_l. f_equal. lia.
Qed.











End AmortizedFlatten.
End QaFk.

Module QaGB.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma priced_loop R b c1 s :
b<=R -> priced R b c1 s ->
(forall res u, evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 ->
priced R b (Loop c1) (dec_clock u)) -> priced R b (Loop c1) s.
Proof.
intros fits body_price IH. unfold priced,allowance in *. fc_intro. rewrite He; cbn [snd].
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct (evaluate (c1, s)) as [res s1] eqn:E1.
cbn [call_args] in Hca.
cbn [flatten] in Hci |- *.
destruct (flatten false c1 n (l + 2) (l :: cs) ((l + 1) :: bs)) as [xs [nr1 m1]] eqn:F1.
cbn [FST fst] in Hci |- *. rewrite ?append_Append, ?append_List in Hci |- *.
rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
assert (Hci_all : True -> code_installed (pc t1) (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) (labSem.code t1)) by (intros _; exact Hci).
ci_split.
match goal with
| H1 : loc_to_pc n l _ = SOME ?P1, H2 : loc_to_pc n (l + 1) _ = SOME ?P2 |- _ =>
rename H1 into Ll; rename H2 into Ll1
end.
assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) ((l :: cs) ++ ((l + 1) :: bs) ++ [0])).
{ unfold is_true in *. rewrite EVERY_Forall in Hev |- *. cbn [app]. constructor; [rewrite Ll; reflexivity|].
apply Forall_app in Hev as [Hc Hbs]. apply Forall_app; split; [exact Hc|].
constructor; [rewrite Ll1; reflexivity|exact Hbs]. }
cbn [snd] in body_price. destruct (body_price false res s1 n (l + 2) (l :: cs) ((l + 1) :: bs) t1 E1
ltac:(intros ->; destruct (cont_loop (SOME Error)) eqn:X; [discriminate X|];
injection He as <- <-; exact (Hr eq_refl))
Hs Hca ltac:(cbn [fst]; rewrite F1; ci_at) Hev1) as (ck & t2 & bound & remain & Hp).

cbn [fst] in Hp. rewrite F1 in Hp. cbn [FST fst] in Hp.
match goal with
| H : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n l)) _ _ _) |- _ => rename H into Hjmp
end.
destruct (cont_loop res) eqn:Ecl.
-  
assert (J : (forall ck1, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck + ck1) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t2 + ck1) t2)) /\
len_reg t2 = len_reg t1 /\ ptr_reg t2 = ptr_reg t1 /\ len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\ link_reg t2 = link_reg t1 /\
isPREFIX (labSem.code t1) (labSem.code t2) /\ state_rel s1 t2 /\
asm_fetch_aux (pc t2) (labSem.code t2) = SOME (LabAsm (Jump (Lab n l)) (n2w 0) [] 0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as [->| ->].
- cbn [fc_post halt_view OPTION_MAP] in Hp. destruct Hp as (A & B & C & D & E & F & G & Hpc & Hs1).
repeat (split; [assumption|]).
rewrite Hpc. exact (afa_isPREFIX _ _ _ _ (conj Hjmp G)).
- cbn [fc_post halt_view OPTION_MAP result_view] in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as (A & B & C & D & E & F & G & Hs1 & Hj). cbn [code_installed is_Label] in Hj.
repeat (split; [assumption|]). exact (proj1 Hj). }
destruct J as (Hev2 & R1 & R2 & R3 & R4 & R5 & Hpre & Hs1 & Hj).
pose proof (sr_clock _ _ Hs1) as Hc2.
destruct (clock s1 =? 0) eqn:Ec0.
+ injection He as <- <-. apply N.eqb_eq in Ec0. exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. cbn [fc_post halt_view OPTION_MAP result_view].
post_split; try assumption. split; [|lia]. sr_destruct Hs1. lab_cbn. stk_fields. exact Hffi.
+ apply N.eqb_neq in Ec0.
pose proof (evaluate_clock c1 s res s1 E1) as Hc1.
specialize (IH res s1 eq_refl Ecl Ec0). rewrite He in IH. cbn [snd] in IH.
pose proof (evaluate_clock _ _ _ _ He) as C.
pose proof (paid_call R s1 s2 C Ec0) as A.
assert (C' : clock s2 <= clock s1) by (change (clock s2 <= clock s1-1) in C;lia).
rewrite (split_spent R (clock s) (clock s1) (clock s2)) by assumption.
set (t1' := upd_pc (pc t1) (labSem.dec_clock t2)).
assert (Hs1' : state_rel (dec_clock s1) t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hs1).
assert (Ll' : loc_to_pc n l (labSem.code t2) = SOME (pc t1)) by exact (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll Hpre)).
destruct (IH false r s2 n l cs bs t1' He Hr Hs1'
ltac:(cbn [fst call_args]; subst t1'; cbn [upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg]; rewrite R1, R2, R3, R4, R5; exact Hca)
ltac:(cbn [fst flatten]; rewrite F1; cbn [FST fst]; rewrite ?append_Append, ?append_List;
rewrite <- ?app_assoc; cbn [app]; subst t1'; cbn [pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
exact (code_installed_isPREFIX _ _ _ _ (conj (Hci_all Logic.I) Hpre)))
ltac:(subst t1'; exact (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev Hpre))))
as (ck3 & t3 & bound3 & remain3 & Hp3).
cbn [fst flatten] in Hp3. rewrite F1 in Hp3. cbn [FST fst] in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite <- ?app_assoc in Hp3. cbn [app] in Hp3.
exists (ck + ck3), t3. split; [nia|]. split; [exact remain3|].
apply (post_step _ _ _ t1' _ _ _ _ (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) _ _ _); [| exact Hp3 | | | | | | |].
* intros K. rewrite Hev2. subst t1'. apply (jump_taken0 t2 n l (n2w 0) [] 0); [lia|exact Hj|exact Ll'].
* exact R1.
* exact R2.
* exact R3.
* exact R4.
* exact R5.
* exact Hpre.
* reflexivity.
-  
injection He as <- <-.
destruct res as [x|]; [|discriminate Ecl].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in Ecl |- *.
+ exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ destruct (k =? 0) eqn:Ek.
* apply N.eqb_eq in Ek; subst k. exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|].
cbn [fc_post halt_view OPTION_MAP result_view] in Hp |- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as (A & B & C & D & E & F & G & _ & Hw).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll1 G)) as Ll1'.
destruct (Hw _ Ll1') as [Hw1 Hw2].
post_split; try assumption. split; [|exact Hw2]. rewrite <- Hw1. len_tac.
* exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ apply N.eqb_neq in Ecl.
exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists ck, t2. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exfalso; exact (Hr eq_refl).
Qed.

End AmortizedFlatten.
End QaGB.

Module QaGC.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.



End AmortizedFlatten.
End QaGC.

Module QaIo.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk QaGB QaGC.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Variable R:N.












End AmortizedFlatten.
End QaIo.

Module QaIZ.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk QaGB QaGC QaIo.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).




End AmortizedFlatten.
End QaIZ.

Module QbZ4.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk QaGB QaGC QaIo.
Import QaIZ.

Import QaPu.

Lemma installed_halt_stub {a c F} (tab:spt (prog a)) reg :
lookup 1 tab=Some (Seq (Inst (Const reg (n2w 0))) (stackLang.Halt reg)) -> halt_assum F c tab.
Proof.
intros entry s [sub Hclk]. pose proof (proj1 (subspt_lookup _ _) sub _ _ entry) as Hl.
rewrite evaluate_eqn. cbn [evaluate_body find_code]. rewrite Hl.
assert (Ec : (clock s =? 0) = false) by (apply N.eqb_neq; exact Hclk).
match goal with |- context [bool_decide ?P] =>
replace (bool_decide P) with true by (symmetry; apply bool_decide_spec; reflexivity) end.
rewrite Ec; cbn [negb]. rewrite fix_clock_evaluate.
rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
rewrite evaluate_eqn; cbn [evaluate_body inst stackSem.assign stackSem.word_exp].
rewrite evaluate_eqn; cbn [evaluate_body].
unfold stackSem.get_var, stackSem.set_var. cbn [stackSem.set_regs stackSem.regs].
rewrite FLOOKUP_UPDATE. destruct (decide (reg = reg)); [|contradiction].
cbn [bad_fun_return]. eexists. split; [reflexivity|]. split; reflexivity.
Qed.
Lemma renamed_halts {c F} : halt_assum F c (fromAList StackNames.renamed).
Proof. eapply installed_halt_stub. rewrite lookup_fromAList. vm_compute. reflexivity. Qed.
Lemma word_flatten_finish {c F} (s:stackSem.state 64 c F) wr out :
code s=fromAList StackNames.renamed -> word_outcome wr out ->
let r:=OPTION_MAP gc.compile_result wr in
halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt (code s) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1).
Proof.
intros code_ok result. destruct wr as [[|ret v| | | | | |]|]; cbn [word_outcome] in result;try contradiction.
all: lazymatch type of result with _ /\ _ => destruct result as [-> ->]; right;exists 1;split; [reflexivity|]; split;[reflexivity|rewrite code_ok;exact renamed_halts]
| _ => subst out;left;reflexivity end.
Qed.
End QbZ4.

Module QcI6.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk QaGB QaGC QaIo.
Import QaIZ.

Section GuestEntry.
Context {c ffi_t:Type}.



End GuestEntry.
End QcI6.

Module QbBc.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk QaGB QaGC QaIo.
Import QaIZ.

Import QaPu.

Import QbZ4 QcI6.
End QbBc.

Module Qa7U.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaC5.

Import QaEb.
Import QaMg QaEP Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiO QaGz.



Import FrontendWords.
Import QaPu QbgQ.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import QaZ7 Qbn9.



Import QbqV QbqW.

Import stackSem.
Import Qbug Qbuh Qboa ExactAllocation.

Import Qbxu QaGA Qbxv AllocationInit Qbxw.



Import QaMW QbBc.
End Qa7U.

Module Qa3M.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYJ QaXr QaXq QaXp QaZ8 Qa1n QaTo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

 
Section Cost.
Context {a:N} {c F:Type}.
Implicit Types (p q:wordLang.prog a) (s:wordSem.state a (N*c) F).
Definition escape (r:option (wordSem.result a)) : N :=
match r with Some (wordSem.Exception _ _) => 1 | _ => 0 end.
Definition charged R b p s :=
budget R b p s + escape (fst (wordSem.evaluate (p,s))).
Lemma tick_free ac s : bounded_goal 0 ac (wordLang.Tick,s).
Proof.
goal_intro. wev Hev. cbn [comp] in Hcomp. injection Hcomp as <- <- <-.
pose proof H as HS0. sr_destr HS0.
exists 0. rewrite set_clock_add0, ev_tick, <- Hclock.
destruct (wordSem.clock s =? 0) eqn:Ec; injection Hev as <- <-.
- eexists; eexists; split; [lia|]. split; [reflexivity|]. cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi2|exact Hclock].
- eexists; eexists; split; [lia|]. split; [reflexivity|]. cbn [option_map]. rewrite bd_neq_false.
apply state_rel_dec_clock, H.
Qed.
Lemma raised ac n s R : bounded_goal (charged R 0 (wordLang.Raise n) s) ac (wordLang.Raise n,s).
Proof.
destruct (wordSem.evaluate (wordLang.Raise n,s)) as [z u] eqn:E.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls [run [good _]]. congruence. }
eapply widen with (b:=1); [|apply primitive_simulation; reflexivity].
unfold charged. rewrite E. wev E.
destruct (wordSem.get_var n s); [|injection E as <- _; contradiction].
destruct (wordSem.jump_exc s) as [[v [x y]]|]; injection E as <- _; [cbn [fst escape]; lia|contradiction].
Qed.
Lemma charged_sequence R b d ac p q s :
bounded_goal (charged R b p s) ac (p,s) ->
(forall u, wordSem.evaluate (p,s)=(None,u) -> bounded_goal (charged R d q u) ac (q,u)) ->
bounded_goal (charged R (b+d) (wordLang.Seq p q) s) ac (wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact (sequence_simulation ac p q s _ (charged R d q) first next)].
unfold sequence_grade,charged,budget. rewrite wev_seq. destruct (wordSem.evaluate (p,s)) as [r u] eqn:E.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as le1.
destruct r as [r|]; cbn [fst snd escape].
- rewrite bool_decide_eq_false_2 by discriminate; cbn [fst snd escape]; lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct (wordSem.evaluate (q,u)) as [z v] eqn:D. cbn [fst snd escape].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ D)) as le2.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma charged_branch R b d ac cmp r ri p q s :
bounded_goal (charged R b p s) ac (p,s) -> bounded_goal (charged R d q s) ac (q,s) ->
bounded_goal (charged R (N.max b d) (wordLang.If cmp r ri p q) s) ac (wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact (branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold branch_grade,charged,budget. rewrite (wordSem.evaluate_eqn (wordLang.If cmp r ri p q) s).
cbn [wordSem.evaluate_body]. destruct (wordSem.get_var r s) as [x|]; [|apply N.le_0_l].
destruct (wordSem.get_var_imm ri s) as [y|]; [|apply N.le_0_l].
destruct (wordSem.word_cmp cmp x y) as [[|]|]; [lia|lia|apply N.le_0_l].
Qed.
Lemma charged_loop R b ac names p en s : b<=R ->
(forall x, wordSem.cut_state (names,LN) s=Some x -> bounded_goal (charged R b p x) ac (p,x)) ->
(forall x r u, wordSem.cut_state (names,LN) s=Some x -> wordSem.evaluate (p,x)=(r,u) ->
wordSem.cont_loop r=true -> wordSem.clock u<>0 -> bounded_goal (charged R b (wordLang.Loop names p en) (wordSem.dec_clock u))
ac (wordLang.Loop names p en,wordSem.dec_clock u)) ->
bounded_goal (charged R b (wordLang.Loop names p en) s) ac (wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact (loop_step ac names p en s (charged R b p) (charged R b (wordLang.Loop names p en)) body again)].
unfold loop_step_grade,charged,budget. rewrite (wev_loop names p en s).
destruct (wordSem.cut_state (names,LN) s) as [x|] eqn:X; [|apply N.le_0_l].
pose proof (proj1 (wcut_state_fields _ _ _ X)) as Xc. rewrite Xc.
destruct (wordSem.evaluate (p,x)) as [r u] eqn:U. cbn [fst snd escape].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ U)) as Uc. rewrite Xc in Uc.
destruct (wordSem.cont_loop r) eqn:Loop.
- assert (A : escape r=0) by (destruct r as [[| | | | | | |]|]; try discriminate; reflexivity). rewrite A. destruct (wordSem.clock u=?0) eqn:H.
+ unfold wordSem.flush_state; cbn [fst snd escape]; ws_fields; lia.
+ apply N.eqb_neq in H.
destruct (wordSem.evaluate (wordLang.Loop names p en,wordSem.dec_clock u)) as [z v] eqn:V. cbn [fst snd escape].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ V)) as Vc.
unfold wordSem.dec_clock in Vc |- *; ws_fields.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
- rewrite N.add_0_r. destruct (bool_decide (r=Some (wordSem.Break 0))) eqn:Br; [apply bool_decide_spec in Br; subst r|destruct r as [[| | | | | | |]|]; reflexivity].
destruct (wordSem.cut_state (en,LN) u) as [v|] eqn:V; [|reflexivity].
cbn [fst snd escape]. rewrite (proj1 (wcut_state_fields _ _ _ V)); reflexivity.
Qed.
End Cost.
End Qa3M.

Module QcI7.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYJ QaXr QaXq QaXp QaZ8 Qa1n QaTo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3M.
Import code.
 
Section Segments.
Context {a:N}.
 
Definition premium (dest:option N) := match dest with
| Some n=>if n=?66 then 2 else 0
| None =>2 end.
Definition is_tick (p:wordLang.prog a) := match p with wordLang.Tick=>true|_=>false end.
Fixpoint segment_price (p : wordLang.prog a) :=
match p with
| wordLang.Seq l r =>combine (fun b d=>if is_tick l then b+d-2 else b+d) (segment_price l) (segment_price r)
| wordLang.If _ _ _ l r=>combine N.max (segment_price l) (segment_price r)
| wordLang.Loop _ body _=>match segment_price body with Some b=>if b<=?1 then Some b else None|None=>None end
| wordLang.Call None d _ None=>Some (premium d)
| wordLang.Call None _ _ (Some _)=>None
| wordLang.Call (Some (_,(_, (ret,_)))) d _ h=>combine (fun x y=>premium d + N.max x y) (segment_price ret)
(match h with Some (_, (q,_))=>segment_price q|None=>Some 0 end)
| wordLang.Tick | wordLang.Raise _ => Some 0
| _=>primitive_price p end.
Definition program_rate (ds : list (N*(N*wordLang.prog a))) :=
List.fold_right (fun f acc=>combine (fun b=>N.max (b-premium (Some (fst f)))) (segment_price (snd(snd f))) acc) (Some 1) ds.
Definition priced_code (code0 : num_map (N*wordLang.prog a)) rate := forall idx ns p, lookup idx code0=Some(ns,p) ->
exists b, segment_price p=Some b /\ b<=rate+premium (Some idx).
Lemma program_rate_sound ds rate : program_rate ds=Some rate -> priced_code (fromAList ds) rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L; apply ALOOKUP_In in L.
induction ds as [|[i [m q]] ds IH] in rate,computed,L|-*; [contradiction|].
change (combine (fun b=>N.max (b-premium (Some i))) (segment_price q) (program_rate ds)=Some rate) in computed.
destruct (segment_price q) as [x|] eqn:X,(program_rate ds) as [y|] eqn:Y; try discriminate computed.
injection computed as <-. destruct L as [E|L].
- injection E as <- _ <-; eexists; split; [exact X|]. unfold premium; lia.
- destruct (IH _ eq_refl L) as [b [B le]]; exists b; split; [exact B|lia].
Qed.
Lemma priced_no_install p : forall b, segment_price p=Some b -> wordConvs.no_install p.
Proof.
revert p; fix IH 1; intros p b B; destruct p; cbn [segment_price primitive_price] in B;
unfold wordConvs.no_install; cbn [wordConvs.not_created_subprogs]; try discriminate B; try exact Logic.I; try discriminate.
- destruct o as [[vs [live [ret labels]]]|],o1 as [[v [handler [l1 l2]]]|]; cbn [combine] in B; try discriminate.
all: try unfold combine in B; repeat match type of B with context [match segment_price ?q with _=>_ end]=>destruct (segment_price q) eqn:? end; try discriminate.
all: repeat split; try discriminate; first [eapply IH; eassumption|exact Logic.I].
- unfold combine in B; destruct (segment_price p1) eqn:X,(segment_price p2) eqn:Y; try discriminate.
split; [eapply IH; exact X|eapply IH; exact Y].
- unfold combine in B; destruct (segment_price p1) eqn:X,(segment_price p2) eqn:Y; try discriminate.
split; [eapply IH; exact X|eapply IH; exact Y].
- destruct (segment_price p) eqn:X; try discriminate. eapply IH; exact X.
Qed.
End Segments.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F).
Lemma continuation_price ret dest args h b r u q y :
segment_price (wordLang.Call ret dest args h)=Some b -> call_follow ret h r u=Some(q,y) ->
exists d, segment_price q=Some d /\ premium dest+d<=b.
Proof.
destruct ret as [[vs [live [p labels]]]|]; [|destruct h; simpl; discriminate].
destruct h as [[v [handler labels']]|]; cbn [segment_price call_follow]; unfold combine;
destruct (segment_price p) eqn:P; try discriminate.
all: repeat match goal with |- context[match segment_price ?t with _=>_ end] => destruct (segment_price t) eqn:? end; try discriminate.
all: intros E; injection E as <-; destruct r as [[| | | | | | |]|]; try discriminate;
repeat match goal with |- context[match wordSem.pop_env ?st with _=>_ end]=>destruct (wordSem.pop_env st) end; try discriminate;
intros E; injection E as <- <-; eexists; split; first [eassumption|lia].
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state; destruct (wordSem.cut_env _ _); [|discriminate]; intros E; injection E as <-; reflexivity. Qed.
Lemma priced_code_preserved R b (p:wordLang.prog a) s r u : priced_code (wordSem.code s) R ->
segment_price p=Some b -> wordSem.evaluate (p,s)=(r,u) -> wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code; split; [exact run|].
split; [eapply priced_no_install; exact price|]. intros i n q found.
destruct (table i n q found) as [d [D _]]; eapply priced_no_install; exact D.
Qed.

Lemma child_credit ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
exists idx n, lookup idx (wordSem.code s)=Some(n,p) /\ premium (Some idx)<=premium dest.
Proof.
intros C. destruct (child_fields _ _ _ _ _ _ _ C) as (_ & _ & i & n & L).
destruct dest as [d|].
- unfold call_child in C. destruct (wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct (lookup d (wordSem.code s)) as [[m q]|] eqn:E; [|discriminate].
destruct (LENGTH _ =? m); [|discriminate].
destruct ret as [[vs [live rest]]|]; cbn in C.
+ destruct (wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m; split; [exact E|lia].
+ injection C as <- _. exists d,m; split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. destruct (_=?_); lia.
Qed.

Lemma call_credit ret dest args h b :
segment_price (wordLang.Call ret dest args h : wordLang.prog a)=Some b ->
premium dest<=b.
Proof.
destruct ret as [[vs [live [p labels]]]|],h as [[v [handler labs]]|]; cbn [segment_price combine]; try unfold combine;
repeat match goal with |- context[match segment_price ?p with _=>_ end]=>destruct (segment_price p) end;
try discriminate; intros E; injection E as <-; lia.
Qed.

Lemma split_budget ac R b ret dest args h s :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal (budget R (R+premium dest) p x) ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal (budget R b q y) ac (q,y)) ->
bounded_goal (budget R (premium dest + b) (wordLang.Call ret dest args h) s) ac (wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct (wordSem.clock s=?0) eqn:zero.
{ apply N.eqb_eq in zero. eapply widen; [apply (N.le_0_l)|].
change (bounded_goal (0+0) ac (wordLang.Call ret dest args h,s)).
apply call_components; intros; contradiction. }
apply N.eqb_neq in zero. destruct (call_child ret dest args h s) as [[p x]|] eqn:C.
2:{ eapply widen; [apply N.le_0_l|]. change (bounded_goal (0+0) ac (wordLang.Call ret dest args h,s)).
apply call_components; intros; congruence. }
destruct (wordSem.evaluate(p,x)) as [r u] eqn:E.
destruct (wordSem.evaluate(wordLang.Call ret dest args h,s)) as [z v] eqn:D.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs n bs' n' sp ls [run [good _]]. congruence. }
pose proof (call_path _ _ _ _ _ _ _ _ _ _ _ C zero E D ok) as path.
pose proof (proj1 (proj2 (child_fields _ _ _ _ _ _ _ C))) as Xc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (B : forall q y, call_child ret dest args h s=Some(q,y) -> wordSem.clock s<>0 -> bounded_goal (budget R (R+premium dest) p x) ac (q,y)).
{ intros q y found nz. rewrite C in found; injection found as <- <-. exact (body p x eq_refl nz). }
destruct (call_follow ret h r u) as [[q y]|] eqn:K.
- pose proof (proj2 (follow_fields _ _ _ _ _ _ K)) as Yc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ path)) as Vc.
eapply widen with (b:=budget R (R+premium dest) p x + budget R b q y).
+ unfold budget. rewrite E,D,path; cbn [snd]. rewrite Xc,Yc.
replace (wordSem.clock s-wordSem.clock v) with (1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-.
rewrite K in next; injection next as <- <-. exact (cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with (b:=budget R (R+premium dest) p x + 0).
+ unfold budget. rewrite E,D; cbn [snd]. rewrite Xc.
replace (wordSem.clock s-wordSem.clock u) with (1+((wordSem.clock s-1)-wordSem.clock u)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-. congruence.
Qed.
Lemma charged_call ac R b ret dest args h s :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal (budget R (R+premium dest) p x) ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal (charged R b q y) ac (q,y)) ->
bounded_goal (charged R (premium dest + b) (wordLang.Call ret dest args h) s) ac (wordLang.Call ret dest args h,s).
Proof.
intros body cont.
destruct (wordSem.evaluate(wordLang.Call ret dest args h,s)) as [z v] eqn:D.
destruct (decide (z=Some wordSem.Error)) as [err|ok].
{ intros k f fs r' u' t bs i bs' i' sp ls [run [good _]]. congruence. }
eapply widen with (b:=budget R (premium dest + (b+escape z)) (wordLang.Call ret dest args h) s).
- unfold charged,budget. rewrite D; cbn [fst]; lia.
- apply split_budget; [exact body|]. intros p x r u q y C nz E K.
pose proof (call_path _ _ _ _ _ _ _ _ _ _ _ C nz E D ok) as path. rewrite K in path.
eapply widen; [|exact (cont p x r u q y C nz E K)].
unfold charged,budget. rewrite path; cbn [fst]; lia.
Qed.
Lemma reserve R b cap ac p s : b<cap ->
bounded_goal (charged R b p s) ac (p,s) -> bounded_goal (budget R cap p s) ac (p,s).
Proof.
intros lt. apply widen. unfold charged,budget.
destruct (fst (wordSem.evaluate (p,s))) as [[| | | | | | |]|]; cbn [escape]; lia.
Qed.
 
Lemma tick_suffix R d ac q s : 2<=R ->
(forall u,wordSem.evaluate(wordLang.Tick,s)=(None,u) -> bounded_goal (charged R d q u) ac (q,u)) ->
bounded_goal (charged R (d-2) (wordLang.Seq wordLang.Tick q) s) ac (wordLang.Seq wordLang.Tick q,s).
Proof.
intros pos next. eapply widen; [|exact (sequence_simulation ac wordLang.Tick q s _ (charged R d q) (tick_free ac s) next)].
unfold sequence_grade,charged,budget. rewrite wev_seq.
rewrite (wordSem.evaluate_eqn wordLang.Tick); cbn [wordSem.evaluate_body].
destruct (wordSem.clock s=?0) eqn:T.
- apply N.le_0_l.
- apply N.eqb_neq in T. rewrite bool_decide_eq_true_2 by reflexivity.
destruct (wordSem.evaluate (q,wordSem.dec_clock s)) as [z v] eqn:E.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as C.
change (wordSem.clock v<=wordSem.clock s-1) in C.
cbn [fst snd]. change (wordSem.clock (wordSem.dec_clock s)) with (wordSem.clock s-1).
replace (wordSem.clock s-wordSem.clock v) with (1+(wordSem.clock s-1-wordSem.clock v)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r. lia.
Qed.
Lemma priced_positive ds n : @program_rate a ds=Some n -> 1<=n.
Proof.
induction ds as [|[i [m p]] ds IH] in n|-*.
- cbn;intros [= <-];lia.
- cbn [program_rate List.fold_right snd fst];fold (program_rate ds). unfold combine.
destruct (segment_price p), (program_rate ds);try discriminate. intros [= <-]. specialize (IH _ eq_refl);lia.
Qed.
Theorem segment_simulation ac rate cap (positive:2<=rate) : forall p s b,
wordSem.clock s<=cap -> priced_code (wordSem.code s) (rate-1) ->
segment_price p=Some b -> bounded_goal (charged rate b p s) ac (p,s).
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind; intros st0 base S table price;
try solve [eapply widen with (b:=base); [unfold charged,budget; etransitivity; [apply N.le_add_r|apply N.le_add_r]|apply primitive_simulation; exact price]
| injection price as <-; apply raised
| eapply widen; [apply N.le_0_l|apply tick_free]].
- pose proof (call_credit _ _ _ _ _ price) as cover.
match type of cover with premium ?dest <= _ =>
replace base with (premium dest + (base-premium dest)) by lia end.
apply charged_call.
+ intros q x C nz. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (child_credit _ _ _ _ _ _ _ C) as (j & m & L & P).
destruct (table _ _ _ L) as (d & D & le).

eapply reserve with (b:=d).
* lia.
* eapply (lower (wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D].
+ intros p x r u q y C nz E K. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (table _ _ _ found) as (d & D & le). destruct (continuation_price _ _ _ _ _ _ _ _ _ price K) as (e & Q & bound).
destruct (follow_fields _ _ _ _ _ _ K) as [Yc Yk]. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) (rate-1)) by now rewrite code.
pose proof (priced_code_preserved _ _ _ _ _ _ T D E) as Ucode.
eapply widen with (b:=charged rate e q y); [unfold charged,budget; lia|].
eapply (lower (wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q].
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. destruct (is_tick p1) eqn:T.
{ assert (Eq:p1=wordLang.Tick) by (destruct p1;try discriminate;reflexivity).
subst p1. injection B as <-. apply tick_suffix;[exact positive|].
intros u E. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;[lia|now rewrite (priced_code_preserved _ 0 wordLang.Tick _ _ _ table eq_refl E)|reflexivity]. }
apply charged_sequence.
+ apply IHp1; try assumption; auto; lia.
+ intros u E. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)). apply IHp2; try exact eq_refl; try lia.
now rewrite (priced_code_preserved _ _ _ _ _ _ table B E).
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. apply charged_branch; [apply IHp1|apply IHp2]; try assumption; try reflexivity; lia.
- assert (L:segment_price p=Some base /\ base<=1).
{ cbn [segment_price] in price. destruct (segment_price p);try discriminate.
destruct (_<=?_) eqn:Z;try discriminate. injection price as <-;split;[reflexivity|now apply N.leb_le]. }
destruct L as [P L]. apply charged_loop; [lia| |].
+ intros x C. apply IHp; [rewrite (proj1 (wcut_state_fields _ _ _ C)); exact S|now rewrite (cut_code _ _ _ C)|exact P].
+ intros x r u C E again nz. pose proof (proj1 (wcut_state_fields _ _ _ C)) as clk.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) (rate-1)) by now rewrite (cut_code _ _ _ C).
pose proof (priced_code_preserved _ base p _ _ _ T P E) as Ucode.
apply (lower (wordSem.clock (wordSem.dec_clock u))); [unfold wordSem.dec_clock; ws_fields; lia|apply N.le_refl|change (priced_code (wordSem.code u) (rate-1)); now rewrite Ucode|exact price].
Qed.

Corollary entry_simulation ac ds rate dest args s :
program_rate ds=Some rate -> premium dest=0 -> wordSem.code s=fromAList ds ->
bounded_goal ((rate+1)*wordSem.clock s) ac (wordLang.Call None dest args None,s).
Proof.
intros score zero table. pose proof (priced_positive _ _ score). eapply widen with (b:=budget (rate+1) 0 (wordLang.Call None dest args None) s).
- unfold budget; rewrite N.add_0_l; apply N.mul_le_mono_l; lia.
- apply budget_call.
+ intros q x C nz. destruct (child_fields _ _ _ _ _ _ _ C) as (code0 & clk & idx & n & found).
destruct (child_credit _ _ _ _ _ _ _ C) as (j & m & L & P). rewrite table in L. destruct (program_rate_sound ds rate score _ _ _ L) as (d & D & le).
apply (reserve _ d); [lia|].
apply (segment_simulation ac (rate+1) (wordSem.clock x) ltac:(lia)); [lia| |exact D].
rewrite code0,table,N.add_sub. exact (program_rate_sound ds rate score).
+ intros p x r u q y C nz E K. discriminate K.
Qed.
End Soundness.

Example optimized_rate : program_rate WordPipeline.optimized = Some 1.
Proof. vm_compute. reflexivity. Qed.
End QcI7.

Module Qc6U.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import QcI7.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ds rate ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
program_rate ds=Some rate -> premium (Some start)=0 -> wordSem.code s=fromAList ds ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=(rate+1)*wordSem.clock s /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ds rate ac start s k res s1 t lens price zero code (Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct (entry_simulation ac ds rate (SOME start) [0] s price zero code k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
(LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck, t1, res1. split; [exact bound|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct (decide (OPTION_MAP compile_result res = res1)) as [E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by (intros C; exact (C E)).
destruct res as [[x ys|x y|bn|cn| | |fe|]|];
first [ exact HR
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ (proj1 HR))
| destruct HR as (l0 & l & HR0 & _); exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qc6U.

Module QbiP.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaC5.

Import QaEb.
Import QaMg QaEP Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiO QaGz.



Import FrontendWords.
Import QaPu QbgQ.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import QaZ7 Qbn9.



Import QbqV QbqW.

Import stackSem.
Import Qbug Qbuh Qboa ExactAllocation.

Import Qbxu QaGA Qbxv AllocationInit Qbxw.



Import QaMW QbBc.



Import Qa7U.
 














 
Definition optimized_budget {c} (allocated:wordSem.state 64 c HostMemory) out events n :=
exists k r u, k<=n /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k allocated)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).

Theorem stack_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=3*n /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as (k & r & u & bound & run & answer & obs).
change (wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k allocated)=(r,u)) in run.
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (safe _ _ _ run) as (mx & depth & fits).
destruct (Qc6U.priced_entry WordPipeline.optimized 1 ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
QcI7.optimized_rate eq_refl eq_refl (conj run (conj ok (comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (extra<=2*k) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.

Theorem raw_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=6*n /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT rel safe cost.
destruct (stack_run_word ac regs lens w t out events n rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (guest_raw_entry t k _ u codeT run ok) as (fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code (fromAList RawCalls.rawCalls) t in
stack_allocProof.CI rest conf raw -> (forall i, fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=6*n /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stack_allocProof.tr rest gcfn conf (stackSem.regs raw) raw))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct (raw_run_word ac regs lens w t out events n codeT rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (allocation_entry rest gcfn conf raw first_name k _ u invariant (allocation_guest_table raw eq_refl oracle) run ok) as (v & exec & trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64 (N*c) HostMemory) (s:stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
let oracle := (I ## (MAP (@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) rename_oracle s in
let before := stack_removeProof.make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList StackNames.renamed -> compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=6*n+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set (raw:=stack_allocProof.make_init guest_data_conf (fromAList RawCalls.rawCalls) co before).
assert (CI:stack_allocProof.CI (stackSem.compile before) guest_data_conf raw).
{ apply allocation_invariant;[apply allocation_entries_sound,guest_allocation_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply initialized_bitmap_bound;[exact D|exact P]]. }
assert (restore:stack_allocProof.tr (stackSem.compile before) (gc_fun before) guest_data_conf (regs raw) raw=before).
{ apply allocation_reconstruct; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold guest_data_conf;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert (raw_eq:set_code (fromAList RawCalls.rawCalls) t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct (allocated_stack_run_word guest_data_conf (stackSem.compile before) (gc_fun before) ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI) empty related safe cost)
as (k & wr & u & bound & exec & ans & obs).
rewrite raw_eq,restore in exec.
assert (ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ ans). }
assert (empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change (FST(SND((I ## (MAP (@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct (co i) as [cf [ds bits]] eqn:E; specialize (empty i); rewrite E in empty; cbn in empty;subst ds;reflexivity. }
destruct (renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as (v & run & trace).
exists (k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QbiP.

Module QbqX.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO QaEQ QaFk QaGB QaGC QaIo.
Import QaIZ.

Import QaPu.

Import QbZ4 QcI6.


 



 
End QbqX.

Module QaZ9.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavO.
Import ZArith.

 
Record price := mk_price {
p_next : option Z; p_return : option Z; p_raise : option Z; p_halt : option Z;
p_break : list (option Z); p_continue : list (option Z) }.

Definition level (l:list (option Z)) (k:N) : option Z := List.nth (N.to_nat k) l None.
Definition charge {a} (P:price) (r:option (result a)) : option Z :=
match r with
| None=>p_next P
| Some(Result _)=>p_return P
| Some(Exception _)=>p_raise P
| Some(stackSem.Halt _) | Some(FinalFFI _)=>p_halt P
| Some(stackSem.Break k)=>level (p_break P) k
| Some(stackSem.Continue k)=>level (p_continue P) k
| Some TimeOut | Some Error=>None end.

Definition nothing := mk_price None None None None [] [].
Definition only_next z := mk_price (Some z) None None None [] [].

Definition zmax (x y:option Z) := match x,y with
| Some a,Some b=>Some(Z.max a b) | Some a,None | None,Some a=>Some a | None,None=>None end.
Fixpoint lmax (x y:list (option Z)) := match x,y with
| a::x,b::y=>zmax a b::lmax x y | [],l | l,[]=>l end.
Definition pmax P Q := mk_price (zmax (p_next P) (p_next Q)) (zmax (p_return P) (p_return Q))
(zmax (p_raise P) (p_raise Q)) (zmax (p_halt P) (p_halt Q))
(lmax (p_break P) (p_break Q)) (lmax (p_continue P) (p_continue Q)).
Definition zshift (d:Z) := option_map (Z.add d).
Definition pshift d P := mk_price (zshift d (p_next P)) (zshift d (p_return P)) (zshift d (p_raise P))
(zshift d (p_halt P)) (List.map (zshift d) (p_break P)) (List.map (zshift d) (p_continue P)).
Definition no_next P := mk_price None (p_return P) (p_raise P) (p_halt P) (p_break P) (p_continue P).
 
Definition pthen P Q := match p_next P with
| Some d=>pmax (no_next P) (pshift d Q) | None=>P end.

Section Credit.
Context {a : N} {c ffi_t : Type}.

Definition spent (s u:stackSem.state a c ffi_t) : Z := Z.of_N (clock s)-Z.of_N (clock u).

 
Definition credited (R:Z) (P:price) (x:prog a*stackSem.state a c ffi_t) : Prop :=
forall (t:bool) r s2 n l cs bs t1,
evaluate x=(r,s2) -> r<>SOME Error -> r<>SOME TimeOut -> state_rel (snd x) t1 ->
call_args (fst x) (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) ->
code_installed (pc t1) (append (FST (flatten t (fst x) n l cs bs))) (labSem.code t1) ->
EVERY (fun k=>IS_SOME (loc_to_pc n k (labSem.code t1))) (cs++bs++[0]) ->
exists b ck t2, charge P r=Some b /\ (Z.of_N ck<=b+R*spent (snd x) s2)%Z /\
(halt_view r<>None -> clock s2<=labSem.clock t2) /\
fc_post r s2 t1 t2 ck (append (FST (flatten t (fst x) n l cs bs))) n cs bs.

 
Definition signature := N -> option price.
Definition body_ok R (sig:signature) (s:stackSem.state a c ffi_t) p :=
forall i, lookup i (code s)=Some p -> exists P, sig i=Some P /\ credited R P (p,s).
End Credit.

 
Definition zle (x y:option Z) := match x,y with
| None,_=>True | Some a,Some b=>(a<=b)%Z | Some _,None=>False end.
Definition ple (P Q:price) := zle (p_next P) (p_next Q) /\ zle (p_return P) (p_return Q) /\
zle (p_raise P) (p_raise Q) /\ zle (p_halt P) (p_halt Q) /\
(forall k,zle (level (p_break P) k) (level (p_break Q) k)) /\
(forall k,zle (level (p_continue P) k) (level (p_continue Q) k)).

Lemma charge_mono {a} P Q (r:option (result a)) b : ple P Q -> charge P r=Some b ->
exists d,charge Q r=Some d /\ (b<=d)%Z.
Proof.
intros (N1 & T & S1 & H & B & K) E.
assert (go:forall x y,zle x y -> x=Some b -> exists d,y=Some d /\ (b<=d)%Z)
by (intros x y L ->; destruct y as [d|]; [exists d; auto|contradiction]).
destruct r as [[]|]; cbn [charge] in E|-*; try discriminate E; eauto.
Qed.
Lemma credited_mono {a c F} R P Q (x:prog a*stackSem.state a c F) :
ple P Q -> credited R P x -> credited R Q x.
Proof.
intros L H t r s2 n l cs bs t1 A B C D E G I.
destruct (H t r s2 n l cs bs t1 A B C D E G I) as (b & ck & t2 & X & Y & Z0).
destruct (charge_mono _ _ _ _ L X) as (d & X' & le). exists d,ck,t2.
split;[exact X'|split;[lia|exact Z0]].
Qed.
 
Lemma credited_flat {a c F} R (P:price) d (x:prog a*stackSem.state a c F) : (0<=R)%Z ->
flat_price d x -> (forall r s2,evaluate x=(r,s2) -> r<>Some Error -> r<>Some TimeOut ->
exists b,charge P r=Some b /\ (Z.of_N d<=b)%Z) -> credited R P x.
Proof.
intros pos H cover t r s2 n l cs bs t1 A B C D E G I.
destruct (H t r s2 n l cs bs t1 A B D E G I) as (ck & t2 & le & rest).
destruct (cover r s2 A B C) as (b & Eb & big). exists b,ck,t2.
split;[exact Eb|split;[|exact rest]].
pose proof (evaluate_clock _ _ _ _ (eq_trans (f_equal evaluate (eq_sym (surjective_pairing x))) A)) as M.
unfold spent. nia.
Qed.
End QaZ9.
