From Candidate Require Import ProofBatch0018 ProofBatch0001 ProofBatch0000 ProofBatch0017 ProofBatch0016 ProofBatch0004 ProofBatch0008 ProofBatch0006 ProofBatch0009 ProofBatch0010 ProofBatch0003 ProofBatch0012 ProofBatch0015 ProofBatch0011 ProofBatch0005 ProofBatch0002 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require backend_common stackLang wordLang stack_rawcall word_to_stack stack_alloc data_to_word labLang stack_to_lab stack_remove stack_names bvl_to_bvi backend word_to_word lab_to_target wordConvs word_depth.
From Galette.cakeml.compiler.backend.semantics Require wordSem stackSem stackProps labSem labProps targetSem backendProps wordConvs targetProps.
From Galette.cakeml.compiler.backend.proofs Require stack_rawcallProof word_gcFunctions stack_allocProof stack_removeProof stack_namesProof lab_filterProof stack_to_labProof backendProof word_depthProof word_simpProof data_to_word_gcProof.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word panLang.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel BaselineArtifactLayout Parameters Challenge NatE Observations.
From InitE.Guest Require HostMemory GasLimit Ast.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack RawCalls StackAllocation StackRemoval StackNames Sections Frontend Maximum.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts stack_swap stack_max clock dec_clock code.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require state_rel gc comp_semantics basic compile_props stack_rel moves inst comp_lemmas syntax comp_correct comp_call.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.num.extra_theories Require bit.
From Stdlib Require Setoid.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapCopyChecked BootstrapInstalledMemory NativeEntryResources PackedWordMemory InstallationDomains SourceMemoryInstallation BootstrapMemory BaselineCertificate.
From InitE.Target Require RegisterNameFacts Configuration.

Module Qz260.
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

Import stack_rawcallProof.
Section Raw.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Lemma with_stack_space (t : state a c ffi_t) : set_stack_space (stack_space t) t=t.
Proof. destruct t; reflexivity. Qed.
Lemma related_clock i s t : state_rel i s t -> clock t=clock s.
Proof. intros (cd & _ & -> & _); reflexivity. Qed.
Ltac raw_bound :=
try solve [apply N.le_0_l];
repeat match goal with H : state_rel ?i ?u ?v |- _ =>
let X:=fresh in pose proof (related_clock i u v H) as X; clear H end;
repeat match goal with H:evaluate (_,?u)=(_,?v) |- _ =>
let X:=fresh in pose proof (evaluate_clock _ _ _ _ H) as X; clear H end;
unfold dec_clock,empty_env in *; stk_fields; cbn [clock set_code set_clock set_stack_space set_var set_regs] in *; lia.
Definition raw_post (i : spt N) (r : option (result a)) (s1 t : state a c ffi_t) (q : prog a) : Prop :=
exists ck t1 k1,
ck<=clock t-clock s1 /\ state_rel i s1 t1 /\
evaluate (q, set_clock (clock t + ck) t) = (r, set_stack_space k1 t1) /\
(r <> SOME TimeOut /\ r <> SOME (Halt (Word (n2w 2))) -> k1 = stack_space t1).

Lemma simple_price i (p : prog a) s t r s1 :
simple p = true -> evaluate (p, s) = (r, s1) -> state_rel i s t -> raw_post i r s1 t p.
Proof.
intros Hs He Hr. destruct (state_rel_inv _ _ _ Hr) as (c0 & -> & Hr').
destruct (evaluate_simple_set_code p s r s1 c0 Hs He) as [Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r, set_clock_clock, E. f_equal.
- intros _; reflexivity.
Qed.
Lemma same_code_price i (q : prog a) s s1 c0 r :
state_rel i s (set_code c0 s) -> code s1 = code s ->
evaluate (q, set_code c0 s) = (r, set_code c0 s1) ->
raw_post i r s1 (set_code c0 s) q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r, set_clock_clock, E. reflexivity.
- intros _; reflexivity.
Qed.
Theorem raw_simulation : forall (x : prog a * state a c ffi_t) t i r s1,
evaluate x = (r, s1) -> r <> SOME Error -> state_rel i (snd x) t ->
raw_post i r s1 t (comp_top i (fst x)) /\ raw_post i r s1 t (comp i (fst x)).
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Hrel; cbn [fst snd] in *.
destruct (simple p) eqn:Hs.
{ destruct (simple_comp i p Hs) as [E1 E2]; rewrite E1, E2; split; eapply simple_price; eauto. }
destruct p; try discriminate Hs.
- (* Call *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct o as [[rh [lr [l1 l2]]]|].
2: { (* no return handler: comp is the identity *)
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (Call NONE s0 o0)) by (split; exact G).
destruct (find_code s0 (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct (find_code_rel _ _ _ _ _ _ Hr' Ef) as (i' & Oi' & Ef').
destruct (negb (bool_decide (o0 = NONE))) eqn:Eh; [injection He as <- <-; congruence|].
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode. rewrite Ef', Eh, Ez; reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s) (Call NONE s0 o0, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Hd) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', Eh, clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate, E, Eb. reflexivity. }
set (h' := match o0 with None => None | Some (p2, (k1, k2)) => Some (comp i p2, (k1, k2)) end).
enough (G : raw_post i r s1 (set_code cd s) (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h'))
by (assert (Hc : comp i (Call (Some (rh, (lr, (l1, l2)))) s0 o0) =
Call (Some (comp i rh, (lr, (l1, l2)))) s0 h')
by (subst h'; destruct o0 as [[? [? ?]]|]; reflexivity);
cbn [comp_top]; rewrite Hc; split; exact G).
destruct (find_code s0 (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct (find_code_rel _ _ _ _ _ _ Hr' Ef) as (i' & Oi' & Ef').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode. rewrite Ef', Ez; reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock (set_var lr (Loc l1 l2) s))) as [res s2] eqn:Ev.
assert (Hres : res <> SOME Error) by (intros ->; injection He as <- <-; congruence).
assert (Hcs : clock (dec_clock (set_var lr (Loc l1 l2) s)) < clock s)
by (unfold dec_clock; rewrite clock_set_clock'; change (clock (set_var lr (Loc l1 l2) s)) with (clock s); lia).
assert (Hlt : eval_lt (prog0, dec_clock (set_var lr (Loc l1 l2) s)) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s))
by (apply eval_lt_clock; exact Hcs).
assert (Hd : state_rel i' (dec_clock (set_var lr (Loc l1 l2) s)) (set_code cd (dec_clock (set_var lr (Loc l1 l2) s))))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s2 Ev Hres Hd) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
cbn [fst FST] in E; autorewrite with stkcode in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (O2 : state_ok i (code s2))
by (apply (state_ok_mono _ (code (dec_clock (set_var lr (Loc l1 l2) s)))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))]).
assert (R' : state_rel i s2 t1) by (apply (state_rel_reindex i'); [exact R|exact O2]).
(* the related run up to the callee's result, with [ck'] extra clock *)
assert (Tcall : forall ck', evaluate (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h',
set_clock (clock (set_code cd s) + ck') (set_code cd s)) =
match evaluate (comp_top i' prog0, set_code cd (set_clock (clock (dec_clock (set_var lr (Loc l1 l2) s)) + ck')
(dec_clock (set_var lr (Loc l1 l2) s)))) with
| (SOME (Result x), s3) =>
if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s3) else evaluate (comp i rh, s3)
| (SOME (Exception x), s3) =>
match h' with
| NONE => (SOME (Exception x), s3)
| SOME (h, (l1, l2)) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s3) else evaluate (h, s3)
end
| (NONE, s3) => (SOME Error, s3)
| (SOME (Break _), s3) => (SOME Error, s3)
| (SOME (Continue _), s3) => (SOME Error, s3)
| (res, s3) => (res, s3)
end).
{ intros ck'. rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', clock_set_clock'.
replace (clock s + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as [[x|x|n|n|w| |f|]|]; try (injection He as <- <-; congruence); try congruence.
+ (* Result *)
destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (rh, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s)) by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr R') as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Result x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3, Ex. exact E2.
+ (* Exception *)
subst h'. destruct o0 as [[h [k1' k2']]|]; cbn beta iota in He |- *.
* destruct (bool_decide (x = Loc k1' k2')) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (h, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 (Some (h, (k1', k2'))), s))
by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr R') as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Exception x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3. cbn beta iota. rewrite Ex. exact E2.
* injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+ (* Halt *) injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+ (* TimeOut *) injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+ (* FinalFFI *) injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
- (* Seq *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p1, s)) as [res s'] eqn:Ev.
assert (Hlt1 : eval_lt (p1, s) (Seq p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (GA : raw_post i r s1 (set_code cd s) (Seq (comp i p1) (comp i p2))).
{ destruct res as [res0|].
- injection He as <- <-.
destruct (IH _ Hlt1 _ i _ _ Ev Hr Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1; split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn [FST fst] in E. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E. reflexivity.
- destruct (IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate) Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
cbn [FST fst] in E; rewrite with_stack_space in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (Hlt2 : eval_lt (p2, s') (Seq p1 p2, s)).
{ destruct (N.eq_dec (clock s') (clock s)) as [Ec|Ec];
[right; split; [exact Ec|cbn [psize fst]; lia]|left; cbn [snd]; lia]. }
destruct (IH _ Hlt2 _ i r s1 He Hr R) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [FST fst] in E2.
exists (ck + ck2), t2, k2; split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : @NONE (result a) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3. exact E2. }
split; [cbn [comp_top]; exact GA|].
cbn [comp]; unfold comp_seq.
destruct (dest_case p1 p2) as [[k dest]|] eqn:Edc; [|exact GA].
destruct (sptree.lookup dest i) as [l|] eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as [-> ->]. clear GA Hlt1.
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (O _ _ Eli) as [q Eq].
destruct (L _ _ Eq) as (i' & Oi' & Eq'). cbn [comp_top comp] in Eq'.
(* the original run: StackFree k *)
rewrite evaluate_eqn in Ev; cbn [evaluate_body] in Ev.
destruct (use_stack s) eqn:Eus; cbn [negb] in Ev; [|injection Ev as <- <-; injection He as <- <-; congruence].
destruct (LENGTH (stack s) <? stack_space s + k) eqn:Elen;
[injection Ev as <- <-; injection He as <- <-; congruence|].
injection Ev as <- <-. apply N.ltb_ge in Elen.
(* then the call *)
rewrite evaluate_eqn in He; cbn [evaluate_body find_code] in He.
change (code (set_stack_space (stack_space s + k) s)) with (code s) in He.
rewrite Eq, (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl) in He. cbn [negb] in He.
change (clock (set_stack_space (stack_space s + k) s)) with (clock s) in He.
set (s'' := set_stack_space (stack_space s + k) s) in He.
assert (Hcd : forall X : state a c ffi_t, code X = cd -> sptree.lookup dest (code X) = SOME (Seq (StackAlloc l) (comp i' q)))
by (intros X ->; exact Eq').
destruct (clock s =? 0) eqn:Ez.
{ (* the call times out *)
injection He as <- <-. apply N.eqb_eq in Ez.
destruct (l =? k) eqn:E1; [|destruct (l <? k) eqn:E2].
- exists 0, (set_code cd (empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock; erewrite ev_rawcall by (apply Hcd; reflexivity).
stk_fields; rewrite Ez; reflexivity.
+ intros [H _]; congruence.
- apply N.ltb_lt in E2.
exists 0, (set_code cd (empty_env s'')), (stack_space s + (k - l)). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock.
rewrite (ev_seq_none _ _ _ _ (ev_stackfree (k - l) (set_code cd s) Eus ltac:(stk_fields; lia))).
erewrite ev_rawcall by (apply Hcd; reflexivity). stk_fields; rewrite Ez; reflexivity.
+ intros [H _]; congruence.
- exists 0, (set_code cd (empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock.
rewrite (ev_seq_some _ _ _ (empty_env (set_code cd s)) TimeOut)
by (rewrite ev_tick; stk_fields; rewrite Ez; reflexivity).
reflexivity.
+ intros [H _]; congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite (evaluate_eqn (Seq (StackAlloc l) q)) in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
rewrite (ev_stackalloc l (dec_clock s'') Eus) in He.
replace (stack_space (dec_clock s'')) with (stack_space s + k) in He by reflexivity.
destruct (stack_space s + k <? l) eqn:Ea.
{ (* StackAlloc halts *)
cbn beta iota in He; cbn [bad_fun_return] in He. injection He as <- <-.
apply N.ltb_lt in Ea.
replace (l =? k) with false by (symmetry; apply N.eqb_neq; lia).
replace (l <? k) with false by (symmetry; apply N.ltb_ge; lia).
exists 0, (set_code cd (empty_env (dec_clock s''))), (stack_space s). split; [raw_bound|]. split; [|split].
+ apply (state_rel_same_code _ _ _ _ Hr'); reflexivity.
+ rewrite N.add_0_r, set_clock_clock.
rewrite (ev_seq_none _ _ _ (dec_clock (set_code cd s)))
by (rewrite ev_tick; replace (clock (set_code cd s) =? 0) with false
by (symmetry; apply N.eqb_neq; exact Ez); reflexivity).
rewrite (ev_seq_some _ _ _ (empty_env (dec_clock (set_code cd s))) (Halt (Word (n2w 2))))
by (rewrite ev_stackalloc by exact Eus;
replace (stack_space (dec_clock (set_code cd s)) <? l - k) with true
by (symmetry; apply N.ltb_lt; unfold dec_clock; stk_fields; lia);
reflexivity).
reflexivity.
+ intros [_ H]; congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set (s3 := set_stack_space (stack_space s + k - l) (dec_clock s'')) in He.
destruct (evaluate (q, s3)) as [res2 s4] eqn:Eq3.
destruct (bad_fun_return res2) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hc3 : clock s3 = clock s - 1) by reflexivity.
assert (Hlt3 : eval_lt (q, s3) (Seq (StackFree k) (Call NONE (inl dest) NONE), s))
by (apply eval_lt_clock; rewrite Hc3; lia).
assert (Hd3 : state_rel i' s3 (set_code cd s3))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt3 _ i' res2 s4 Eq3 Hr Hd3) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [FST fst] in E2. autorewrite with stkcode in E2.
assert (R2' : state_rel i s4 t2).
{ apply (state_rel_reindex i'); [exact R2|].
apply (state_ok_mono _ (code s3)); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Eq3))]. }
destruct (l =? k) eqn:E1; [apply N.eqb_eq in E1; subst l|destruct (l <? k) eqn:E2'].
+ exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by (apply Hcd; reflexivity).
replace (clock (set_clock (clock (set_code cd s) + ck2) (set_code cd s)) =? 0) with false
by (symmetry; apply N.eqb_neq; stk_fields; lia).
replace (dec_clock (set_clock (clock (set_code cd s) + ck2) (set_code cd s)))
with (set_code cd (set_clock (clock s3 + ck2) s3)).
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
+ apply N.ltb_lt in E2'.
exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context [evaluate (Seq (StackFree ?n) ?p2, ?X)] =>
rewrite (ev_seq_none _ p2 X _ (ev_stackfree n X Eus
ltac:(unfold set_clock, set_code; cbn [stack_space stack]; lia))) end.
erewrite ev_rawcall by (apply Hcd; reflexivity).
match goal with |- context [(clock ?X =? 0)] =>
replace (clock X =? 0) with false by (symmetry; apply N.eqb_neq; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [clock]; lia) end.
match goal with |- context [evaluate (comp i' q, dec_clock ?X)] =>
replace (dec_clock X) with (set_code cd (set_clock (clock s3 + ck2) s3)) end.
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
+ apply N.ltb_ge in E2'. assert (Hlk : k < l) by (apply N.eqb_neq in E1; lia).
exists (ck2 + 1), t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
rewrite (ev_seq_none _ _ _ (dec_clock (set_clock (clock (set_code cd s) + (ck2 + 1)) (set_code cd s))))
by (rewrite ev_tick; replace (clock (set_clock (clock (set_code cd s) + (ck2 + 1)) (set_code cd s)) =? 0)
with false by (symmetry; apply N.eqb_neq; stk_fields; lia); reflexivity).
match goal with |- context [evaluate (Seq (StackAlloc ?n) _, ?X)] =>
rewrite (ev_seq_none _ _ _ (set_stack_space (stack_space X - n) X))
by (rewrite ev_stackalloc by exact Eus;
replace (stack_space X <? n) with false by (symmetry; apply N.ltb_ge; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [stack_space]; lia);
reflexivity) end.
erewrite ev_rawcall by (apply Hcd; reflexivity).
match goal with |- context [(clock ?X =? 0)] =>
replace (clock X =? 0) with false by (symmetry; apply N.eqb_neq; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [clock]; lia) end.
match goal with |- context [evaluate (comp i' q, dec_clock ?X)] =>
replace (dec_clock X) with (set_code cd (set_clock (clock s3 + ck2) s3)) end.
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
- (* If *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm r0 s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
cbn [comp_top comp].
destruct (wordSem.word_cmp c0 x y) as [[|]|] eqn:Ec; [| |injection He as <- <-; congruence];
[assert (Hlt : eval_lt (p1, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)
|assert (Hlt : eval_lt (p2, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)];
(destruct (IH _ Hlt (set_code cd s) i r s1 He Hr Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)];
enough (G : raw_post i r s1 (set_code cd s) (If c0 n r0 (comp i p1) (comp i p2))) by (split; exact G);
exists ck, t1, k1; split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn; cbn [evaluate_body];
rewrite get_var_set_clock, get_var_imm_set_clock, get_var_set_code, get_var_imm_set_code, Ex, Ey, Ec;
exact E).
- (* Loop *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (Loop (comp i p))) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p, s)) as [res s'] eqn:Ev.
assert (Hlt : eval_lt (p, s) (Loop p, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (Hres : res <> SOME Error) by (intros ->; cbn in He; injection He as <- <-; congruence).
destruct (IH _ Hlt _ i res s' Ev Hres Hr') as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
cbn [fst FST] in E.
destruct (cont_loop res) eqn:Ecl.
2: { injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl; reflexivity.
- intros [H1 H2]; apply K; split; intros ->; [apply H1|apply H2]; reflexivity. }
assert (Hk : k1 = stack_space t1)
by (apply K; destruct (cont_loop_IMP res Ecl) as [->| ->]; split; discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as (cd1 & D1 & Et1 & O1 & L1).
destruct (clock s' =? 0) eqn:Ez.
{ injection He as <- <-. exists ck, (empty_env t1), (stack_space (empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1; rewrite empty_env_set_code; apply (state_rel_same_code _ _ _ _ R); reflexivity.
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl.
replace (clock t1) with (clock s') by (subst t1; reflexivity). rewrite Ez, with_stack_space; reflexivity.
- intros [H _]; congruence. }
apply N.eqb_neq in Ez.
assert (Hcl : clock s' <= clock s) by exact (evaluate_clock _ _ _ _ Ev).
assert (Hlt2 : eval_lt (STOP (Loop p), dec_clock s') (Loop p, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i (dec_clock s') (dec_clock t1))
by (subst t1; rewrite dec_clock_set_code; apply (state_rel_same_code _ _ _ _ R); reflexivity).
destruct (IH _ Hlt2 _ i r s1 He Hr Hd) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2; unfold STOP in E2; cbn [comp] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : res <> SOME TimeOut) by (destruct (cont_loop_IMP res Ecl) as [->| ->]; discriminate).
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3, Ecl, clock_set_clock'.
assert (Hc1 : clock t1 = clock s') by (subst t1; reflexivity).
replace (clock t1 + ck2 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. unfold STOP; exact E2.
- (* JumpLower *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (JumpLower n n0 n1)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [[x|]|] eqn:Ex; try (injection He as <- <-; congruence).
destruct (get_var n0 s) as [[y|]|] eqn:Ey; try (injection He as <- <-; congruence).
destruct (word_cmp Lower x y) eqn:Ec.
2: { injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode;
rewrite Ex, Ey, Ec; reflexivity. }
cbn [find_code] in He.
destruct (sptree.lookup n1 (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ El) as (i' & Oi' & El').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite Ex, Ey, Ec.
cbn [find_code]; rewrite El', Ez; reflexivity. }
apply N.eqb_neq in Ez.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s) (JumpLower n n0 n1, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Hd) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite ?get_var_set_clock, Ex, Ey, Ec.
cbn [find_code]; rewrite El', clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
- (* StoreConsts *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (StoreConsts n n0 o)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (negb (use_store s)) eqn:E1; [injection He as <- <-; congruence|].
destruct (negb (use_alloc s) && IS_SOME o)%bool eqn:E2; [injection He as <- <-; congruence|].
destruct (check_store_consts_opt n n0 o (code s)) eqn:E3; cbn [negb] in He; [|injection He as <- <-; congruence].
destruct (store_const_sem n n0 s) as [r' s'] eqn:E4; injection He as -> ->.
apply same_code_price; [exact Hr'|apply (store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite E1, E2.
replace (check_store_consts_opt n n0 o cd) with true.
+ cbn [negb]; rewrite E4; reflexivity.
+ symmetry; destruct o as [m|]; [|reflexivity]. cbn [check_store_consts_opt] in E3 |- *.
apply bool_decide_spec in E3; apply bool_decide_spec.
destruct Hr' as (c1 & _ & Ec1 & _ & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ E3) as (i' & _ & ->). reflexivity.
- (* LocValue *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (LocValue n n0 n1)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (classical_dec (loc_check (code s) (n0, n1))) as [Hl|]; [|injection He as <- <-; congruence].
injection He as <- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
destruct (classical_dec (loc_check cd (n0, n1))) as [_|Hn]; [reflexivity|exfalso; apply Hn].
destruct Hr' as (c1 & D & Ec1 & _ & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct Hl as [[-> Hd]|(m & e & Hm & Hin)]; [left; split; [reflexivity|rewrite D; exact Hd]|].
right. destruct (L _ _ Hm) as (i' & _ & Hm'). exists m, (comp_top i' e); split; [exact Hm'|].
rewrite (proj2 (get_labels_comp i' e)); exact Hin.
- (* Install *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (Install n n0 n1 n2 n3)) by (split; exact G).
pose proof (install_set_code n n0 n1 n2 n3 cd s) as Ei. rewrite He in Ei.
destruct (install_result _ _ _ _ _ _ _ _ He) as [[-> Ec]|[-> ->]]; [|congruence].
set (F := sptree.fromAList (FST (SND (compile_oracle s 0)))) in *.
exists 0, (set_code (sptree.union cd F) s1), (stack_space s1). split; [apply N.le_0_l|]. split; [|split].
+ pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
exists (sptree.union cd F). rewrite Ec. split; [rewrite !sptree.domain_union, D; reflexivity|].
split; [reflexivity|].
assert (Hsub : sptree.subspt (code s) (sptree.union (code s) F)).
{ apply sptree.subspt_lookup; intros x y Hx; rewrite sptree.lookup_union, Hx; reflexivity. }
split; [exact (state_ok_mono _ _ _ O Hsub)|].
intros m b Hm. rewrite sptree.lookup_union in Hm |- *.
destruct (sptree.lookup m (code s)) as [b0|] eqn:Em.
* injection Hm as <-. destruct (L _ _ Em) as (i' & Oi' & Em').
exists i'; split; [exact (state_ok_mono _ _ _ Oi' Hsub)|rewrite Em'; reflexivity].
* assert (Hn : sptree.lookup m cd = NONE).
{ destruct (sptree.lookup m cd) eqn:Ec'; [|reflexivity]. exfalso.
assert (Hd : sptree.domain cd m) by (apply sptree.domain_lookup; eexists; exact Ec').
rewrite D in Hd; apply sptree.domain_lookup in Hd as [v Hv]; congruence. }
exists LN; split.
-- intros x v Hx; discriminate Hx.
-- rewrite Hn, Hm; f_equal; symmetry; apply (proj1 (comp_LN i b)).
+ rewrite N.add_0_r, set_clock_clock, Ei. reflexivity.
+ intros _; reflexivity.
- (* RawCall *)
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post i r s1 (set_code cd s) (RawCall n)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (sptree.lookup n (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct (dest_Seq prog0) as [[x body]|] eqn:Eds; [|injection He as <- <-; congruence].
assert (prog0 = Seq x body) as -> by (destruct prog0; cbn in Eds; congruence).
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ El) as (i' & Oi' & El'). cbn [comp_top] in El'.
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite El'; cbn [dest_Seq]; rewrite Ez; reflexivity. }
apply N.eqb_neq in Ez.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (body, dec_clock s) (RawCall n, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Hd) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite El'; cbn [dest_Seq]; rewrite clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds (s : state a c F) start k r u :
ALL_DISTINCT (MAP FST ds) -> code s=fromAList ds ->
evaluate (Call None (inl start) None,set_clock k s)=(r,u) -> r<>Some Error ->
exists fuel v, fuel<=2*k /\
evaluate (Call None (inl start) None,set_clock fuel (set_code (fromAList (compile ds)) s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc E Hr.
set (i := collect_info ds LN).
assert (Hrel : state_rel i (set_clock k s) (set_clock k (set_code (fromAList (compile ds)) s))).
{ exists (fromAList (compile ds)). split; [|split; [reflexivity|split]].
- change (code (set_clock k s)) with (code s); rewrite Hc; apply domain_fromAList_compile.
- change (code (set_clock k s)) with (code s); rewrite Hc; apply state_ok_collect_info; exact HD.
- change (code (set_clock k s)) with (code s); rewrite Hc. intros n b Hn.
exists i; split; [apply state_ok_collect_info; exact HD|].
rewrite sptree.lookup_fromAList in Hn |- *. unfold compile; fold i.
rewrite ALOOKUP_MAP; cbv beta; rewrite Hn; reflexivity. }
destruct (raw_simulation (Call NONE (inl start) NONE,set_clock k s) _ i r u E Hr Hrel)
as [(ck & t1 & k1 & B & R & run & _) _].
exists (k+ck),(set_stack_space k1 t1). change (ck<=k-clock u) in B. split; [lia|].
split; [exact run|]. destruct R as (cd & _ & -> & _); reflexivity.
Qed.
End Qz260.

Module Qz261.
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

Import Qz242.

Import Qz243.
Import Qz24a Qz24e Qz20 Qz1e Qz23.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz251 Qz24f.



Import FrontendWords.
Import Qz252 Qz253.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz254 Qz25a Qz25f.



Import Qz226.
Theorem stack_run_for_input {c} ac regs lens input mem (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists fuel wr v, fuel<=57474*SUC(source_overhead+n) /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated related safe mem_ok mem_rel initial ret code stack gc priced src.
destruct (optimized_run_for_input input mem w out events n mem_ok mem_rel initial ret code stack gc priced src)
as (k & r & u & bound & run & answer & obs).
change (wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k allocated)=(r,u)) in run.
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (safe _ _ _ run) as (mx & depth & fits).
destruct (priced_entry WordPipeline.optimized 308 ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
allocated_segment_rate eq_refl (conj run (conj ok (comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (extra<=308*k) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.
End Qz261.

Module Qz262.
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

Import Qz242.

Import Qz243.
Import Qz24a Qz24e Qz20 Qz1e Qz23.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz251 Qz24f.



Import FrontendWords.
Import Qz252 Qz253.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz254 Qz25a Qz25f.



Import Qz260 Qz261.

Import stackSem.
Theorem guest_raw_entry {c} (t : stackSem.state 64 c HostMemory) k r u :
stackSem.code t=fromAList (snd (snd (snd Stack.stackResult))) ->
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->
exists fuel v, fuel<=2*k /\ stackSem.evaluate (stackLang.Call None (inl first_name) None,
stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code E ok. rewrite <- RawCalls.rawCalls_eq.
eapply raw_entry; [|exact code|exact E|exact ok]. vm_compute. reflexivity.
Qed.
Import Qz226.
Theorem raw_run_for_input {c} ac regs lens input mem (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists fuel wr v, fuel<=114948*SUC(source_overhead+n) /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT rel safe M memR init ret code stack gc_ok cost src.
destruct (stack_run_for_input ac regs lens input mem w t out events n rel safe M memR init ret code stack gc_ok cost src)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (guest_raw_entry t k _ u codeT run ok) as (fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
End Qz262.

Module Qz263.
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


Fixpoint fixed_program {a} (p : prog a) : bool :=
match p with
| Seq p q | If _ _ _ p q=>fixed_program p && fixed_program q
| Loop p=>fixed_program p
| Call None _ (Some _)=>false
| Call (Some(p,_)) _ h=>fixed_program p && match h with Some(q,_)=>fixed_program q|None=>true end
| Alloc _ | StoreConsts _ _ (Some _) | Install _ _ _ _ _=>false
| _=>true end.
End Qz263.

Module Qz264.
Import Base.
Import Qz263.


Example raw_allocation_free : List.forallb (fun f=>fixed_program (snd f)) RawCalls.rawCalls=true.
Proof. vm_compute. reflexivity. Qed.
End Qz264.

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
Import Qz263.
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

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "SUBMAP_DOMSUB_both" *)
Local Theorem SUBMAP_DOMSUB_both {K V : Type} `{EK : EqDecision K} : forall (A B : fmap K V) c0, A ⊑ B -> A \\ c0 ⊑ B \\ c0.
Proof.
intros A B c0 H. apply (proj1 (SUBMAP_DOMSUB_gen A B c0)). eapply SUBMAP_TRANS; split; [apply SUBMAP_DOMSUB|exact H].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "SUBMAP_FUPDATE_both" *)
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

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "find_code_IMP_lookup" *)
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
1: { (* Inst *)
destruct (inst i s) as [s1|] eqn:Ei; [|injection H as <- _; exfalso; apply Hr; reflexivity].
injection H as <- <-. unfold LBD, LST in *.
assert (Hlbd' : LENGTH (wordSem.buffer_buffer (data_buffer s)) + (LENGTH (bitmaps s) +
wordSem.space_left (data_buffer s)) < dimword a - 1) by (clear -Hlbd; lia).
destruct (instruction_exact i s s1 regs0 Ei Hs) as (R' & E & HR & Est & Edb & Ebm).
exists 0, R'. split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
replace (inst i (tr compile_rest anything c regs0 s)) with (SOME (tr compile_rest anything c R' s1)) by (symmetry; exact E).
split; [reflexivity|]. split; [exact HR|]. rewrite Est,Ebm,Edb; split; [lia|intros _; exact Hlst]. }
10: { (* ShMemOp *)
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
8: { (* LocValue *)
destruct (classical_dec _) as [Hl|Hl]; [|injection H as <- _; exfalso; apply Hr; reflexivity].
injection H as <- <-.
assert (Hl' : loc_check (fromAList (compile c (toAList (code s)))) (n1, n2))
by (apply loc_check_compile; split; [exact Hl|intros k p Hk; exact (proj1 (Hcode _ _ Hk))]).
exists 0, (regs0 |+ (n0, Loc n1 n2)). split; [lia|]. rewrite N.add_0_r, set_clock_tr, set_clock_same.
cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
autorewrite with tre. destruct (classical_dec _) as [_|Hn]; [|contradiction].
autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len. }
2: { (* Seq *)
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
8: { (* RawCall *)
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
4: { (* JumpLower *)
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
2: { (* If *)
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
2: { (* Loop *)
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
2: { (* StoreConsts *)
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
1: { (* Call *)
rename o into ret, s0 into dest, o0 into h.
destruct ret as [[ret_handler [lr [l1 l2]]]|].
2:{ (* tail call *)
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
(* returning call *)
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
- (* Result *)
cbn beta iota in H.
destruct (negb (bool_decide (x = Loc l1 l2))) eqn:Ex; [injection H as <- _; exfalso; apply Hr; reflexivity|].
assert (Hci2 : CI compile_rest c s2) by (apply (CI_step compile_rest c _ _ s2 _ E1 Hci0 Hb1), Hl1; intros w0; discriminate).
destruct (IH (ret_handler, s2) ltac:(stk_eval_lt) r t H Hr Har Hci2 m n R1 HR1 ltac:(fixed_child) ltac:(fixed_state))
as (ck2 & R2 & Zck2 & Ev2 & HR2 & Hb2 & Hl2).
cbn [fst snd] in Ev2; rewrite Eq1 in Ev2; cbn [fst] in Ev2.
exists (ck1 + ck2), R2. split; [lia|]. call_pre Ef' Ec (ck1 + ck2). compose_clk Ev1 ck2.
rewrite Ex; rewrite Ev2.
split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
- (* Exception *)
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

Module Qz266.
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

Import Qz242.

Import Qz243.
Import Qz24a Qz24e Qz20 Qz1e Qz23.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz251 Qz24f.



Import FrontendWords.
Import Qz252 Qz253.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz254 Qz25a Qz25f.



Import Qz260 Qz261.

Import stackSem.
Import Qz262 Qz264 Qz263 ExactAllocation.

Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList RawCalls.rawCalls ->
(forall i, fst (snd (stackSem.compile_oracle s i))=[]) -> fixed_table s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L; apply ALOOKUP_In in L.
pose proof raw_allocation_free as approved. apply List.forallb_forall with (x:=(idx,p)) in approved; [exact approved|exact L].
- intros i k p H; rewrite oracle in H; discriminate.
Qed.
Import Qz226.
Theorem allocated_stack_run_for_input {c} conf rest gcfn ac regs lens input mem (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code (fromAList RawCalls.rawCalls) t in
stack_allocProof.CI rest conf raw -> (forall i, fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists fuel wr v, fuel<=114948*SUC(source_overhead+n) /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stack_allocProof.tr rest gcfn conf (stackSem.regs raw) raw))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe M memR init ret code stack gc_ok cost src.
destruct (raw_run_for_input ac regs lens input mem w t out events n codeT rel safe M memR init ret code stack gc_ok cost src)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (allocation_entry rest gcfn conf raw first_name k _ u invariant (allocation_guest_table raw eq_refl oracle) run ok) as (v & exec & trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
End Qz266.

Module Qz267.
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
End Qz267.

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

Module Qz269.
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
End Qz269.

Module Qz26a.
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

Import Qz242.

Import Qz243.
Import Qz24a Qz24e Qz20 Qz1e Qz23.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz251 Qz24f.



Import FrontendWords.
Import Qz252 Qz253.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz254 Qz25a Qz25f.



Import Qz260 Qz261.

Import stackSem.
Import Qz262 Qz264 Qz263 ExactAllocation.

Import Qz266 Qz239 Qz267 AllocationInit Qz269.



Local Opaque StackNames.renamed StackAllocation.allocated StackRemoval.removed RawCalls.rawCalls Stack.stackResult WordPipeline.optimized.
Definition guest_data_conf := backend.data_conf baselineBackendConfig.
Definition guest_raw_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList (snd(snd(snd Stack.stackResult)))) co s.
Import Qz226.
Theorem renamed_run_for_input {c} co rename_oracle bm space nregs lens input mem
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
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists fuel wr v, fuel<=114948*SUC(source_overhead+n)+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe M memR init ret codeW stackW gc_ok cost src.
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
destruct (allocated_stack_run_for_input guest_data_conf (stackSem.compile before) (gc_fun before) ac nregs lens input mem w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI) empty related safe M memR init ret codeW stackW gc_ok cost src)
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
End Qz26a.

Module Qz26b.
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
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.

Import semanticsProps.
Import lprefix_lub.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Open Scope N_scope.
Section Setup.
Context {a:N} {c ffi_t:Type}.
Theorem compiled_initial_relation : forall (asm_conf : asm_config a) (code : list (N * (N * wordLang.prog a)))
(t : stackSem.state a c ffi_t) k coracle,
stackSem.code t = fromAList (SND (SND (SND (word_to_stack.compile asm_conf false code)))) /\
k = reg_count asm_conf - (5 + LENGTH (avoid_regs asm_conf)) /\
init_state_ok asm_conf k t coracle /\
ALOOKUP code wordLang.raise_stub_location = NONE /\
ALOOKUP code wordLang.store_consts_stub_location = NONE /\
isPREFIX (FST (word_to_stack.compile asm_conf false code)) (bitmaps t) /\
EVERY (fun '(n, (m, prog)) => flat_exp_conventions prog &&
post_alloc_conventions (reg_count asm_conf - (5 + LENGTH (avoid_regs asm_conf))) prog) code ->
state_rel asm_conf k 0 0 (make_init asm_conf k t (fromAList code) coracle) t [] 0.
Proof.
intros asm_conf code t k coracle (Hcode & Ek & Hi & Hr & Hs & Hpre & Hev).
unfold word_to_stack.compile in Hcode, Hpre. cbv zeta in Hcode, Hpre. rewrite <- Ek in Hcode, Hpre, Hev.
destruct (compile_word_to_stack asm_conf false k code (List [n2w 4], 1)) as [progs [fs [bms i']]] eqn:Ecw.
cbn [FST SND fst snd] in Hcode, Hpre.
assert (HR : state_rel asm_conf k 0 0 (make_init asm_conf k t (fromAList code) coracle) t [] 0).
{ apply init_state_ok_IMP_state_rel. split; [|split; [|split; [|split]]].
- rewrite Hcode, lookup_fromAList. cbn [ALOOKUP]. rewrite decide_True by reflexivity. reflexivity.
- rewrite Hcode, lookup_fromAList. cbn [ALOOKUP].
rewrite decide_False by (cbv; discriminate). rewrite decide_True by reflexivity. reflexivity.
- intros n wp ac' Hl. rewrite lookup_fromAList in Hl.
pose proof (ALOOKUP_In _ _ _ Hl) as Hin. pose proof (EVERY_In _ _ _ Hev Hin) as Hc. cbn in Hc.
apply andb_prop in Hc as [Hf Hp].
split; [exact Hp|]. split; [exact Hf|].
destruct (compile_word_to_stack_IMP_ALOOKUP asm_conf false code k (List [n2w 4]) 1 progs fs bms i' n ac' wp (bitmaps t))
as (bs & i & bs2 & i2 & f & sp & Ecp & B1 & B2 & B3 & B4).
{ split; [exact Ecw|]. split; [exact Hl|]. cbn. split; [lia|]. split; [lia|].
replace (1 - 1) with 0 by reflexivity. rewrite DROP_0_eq. exact Hpre. }
exists bs, i, bs2, i2, f, sp. split; [exact Ecp|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
rewrite Hcode, lookup_fromAList. cbn [ALOOKUP].
assert (Hn1 : n <> wordLang.raise_stub_location) by (intros ->; congruence).
assert (Hn2 : n <> wordLang.store_consts_stub_location) by (intros ->; congruence).
rewrite !decide_False by congruence. exact B4.
- rewrite Hcode, !domain_fromAList. cbn [MAP List.map fst].
rewrite (MAP_FST_compile_word_to_stack _ _ _ _ _ _ _ Ecw).
apply set_ext. intros x. unfold pred_set.INSERT, pred_set.IN. unfold is_true. rewrite !MEM_In. cbn [In].
split; intros H; (destruct H as [H|[H|H]]; [left; congruence|right; left; congruence|right; right; exact H]).
- exact Hi. }
exact HR.
Qed.
End Setup.
End Qz26b.

Module Qz26c.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.
Definition allocated_start input ms :=
stack_removeProof.make_init_any guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList StackAllocation.allocated) (removed_start input ms).
Definition compiled_stack_start input ms := guest_raw_input stack_oracle (allocated_start input ms).
Definition word_oracle (_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) :=
((LENGTH bitmaps,guest_target_config),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.full_make_init (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit
guest_frame_reg (asm.addr_offset ac) bitmaps Qz23c.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold Qz23c.guest_stack,guest_data_conf. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq.
change (stack_to_lab.jump (backend.stack_conf baselineBackendConfig)) with false.
fold guest_gen.
fold guest_heap_limit guest_frame_reg.

assert (cd:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location StackAllocation.allocated=StackRemoval.removed) by exact StackRemoval.removed_eq.
rewrite cd.
rewrite StackNames.renamed_eq.

change (stack_removeProof.make_init_opt guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList StackAllocation.allocated) (removed_start input ms)=Some v) in opt.
fold guest_names.
match goal with |- (stack_allocProof.make_init _ _ _ (stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _ (stack_namesProof.make_init _ _ ?o2 (stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) = _ =>
change o1 with stack_oracle; change o2 with stack_oracle; change o3 with stack_oracle;
assert (E:rs=MAP (stack_names.find_name guest_names) [2;3;4]) by (vm_compute;reflexivity); try rewrite E
end.
fold (named_start input ms). fold (removed_start input ms).

refine (f_equal (fun x => (compiled_stack_start input ms,x)) _). change (stack_removeProof.make_init_opt guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) (removed_start input ms)=Some (allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
comp_semantics.init_state_ok ac CompilerConfig.regs (compiled_stack_start input ms) word_oracle.
Proof.
intro R. eapply (stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps (List.tl bitmaps) word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact (concrete_full_init input ms R)].
Qed.
End Qz26c.

Module Qz26d.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz26c.


Definition compiled_word_start input ms :=
comp_semantics.make_init ac CompilerConfig.regs (compiled_stack_start input ms) (fromAList WordPipeline.optimized) word_oracle.
Local Opaque allocated_start stack_removeProof.make_init_any.
Lemma raw_input_bitmaps {c F} co (s:stackSem.state 64 c F) :
stackSem.bitmaps (guest_raw_input co s)=stackSem.bitmaps s.
Proof. reflexivity. Qed.
Lemma installed_stack_bitmaps input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stackSem.bitmaps (compiled_stack_start input ms)=Artifacts.bitmaps.
Proof.
unfold compiled_stack_start;rewrite raw_input_bitmaps.
Local Transparent allocated_start. unfold allocated_start;rewrite stack_removeProof.make_init_any_bitmaps.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
rewrite opt;reflexivity.
Qed.
Lemma optimized_conventions : EVERY (fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions (reg_count ac-(5+LENGTH (avoid_regs ac))) prg) WordPipeline.optimized.
Proof.
assert (HNS : EVERY (fun '(_,(_,prg)) => bool_decide (wordConvs.no_share_inst prg \/ ISA ac <> Ag32)) Frontend.words).
{ apply EVERY_Forall; apply Forall_forall; intros [n [m prg]] H; apply bool_decide_spec; right;discriminate. }
destruct (backendProof.compile_to_word_conventions2 _ _ _ _ _ (conj WordPipeline.word_pipeline_eq HNS)) as [_ [_ H]].
apply EVERY_Forall;apply EVERY_Forall in H;eapply Forall_impl;[|exact H].
intros [n [m prg]] HC;apply bool_decide_spec in HC;apply andb_true_iff;exact (conj (proj1 HC) (proj1 (proj2 HC))).
Qed.
Local Opaque allocated_start.
Lemma raw_input_code {c F} co (s:stackSem.state 64 c F) :
stackSem.code (guest_raw_input co s)=fromAList (snd(snd(snd Stack.stackResult))).
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0 (compiled_word_start input ms) (compiled_stack_start input ms) [] 0.
Proof.
unfold compiled_word_start. apply compiled_initial_relation.
rewrite Stack.stackResult_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact (initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite (installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert (E:fst Stack.stackResult=Artifacts.bitmaps) by (vm_compute;reflexivity).
change (isPREFIX (fst Stack.stackResult) Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End Qz26d.

Module Qz26e.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz26c.


Import Qz26d.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Lemma installed_read_pointers input ms :
stack_removeProof.read_pointers (removed_start input ms) = (n2w sourceBase,(n2w stackStart,n2w ramEnd)).
Proof.
assert (reg: forall r,In r [2;3;4] -> FLOOKUP (stackSem.regs (removed_start input ms)) r =
Some (labSem.read_reg (stack_names.find_name guest_names r) (guest_lab_start input ms))).
{ intros r H. apply stack_to_labProof.initial_renamed_regs; [apply riscv_names_bijective|exact H]. }
unfold stack_removeProof.read_pointers; rewrite (reg 2),(reg 3),(reg 4) by (simpl;auto).
destruct bootstrap_endpoint_heap_registers as (_ & A & B & C).
change ((asmSem.regs bootstrapEndpoint 11,(asmSem.regs bootstrapEndpoint 12,asmSem.regs bootstrapEndpoint 13)) = (n2w sourceBase,(n2w stackStart,n2w ramEnd))).
rewrite A,B,C;reflexivity.
Qed.
Lemma opt_init_limits {a c F} gen mh bm dsp co jump off k cd (s t:stackSem.state a c F) :
stack_removeProof.make_init_opt gen mh bm dsp co jump off k cd s=Some t ->
stack_removeProof.stack_heap_limit_ok t (stack_removeProof.get_stack_heap_limit mh (stack_removeProof.read_pointers s)).
Proof.
unfold stack_removeProof.make_init_opt.
destruct (evaluate _) as [[r|] u];[discriminate|].
destruct (classical_dec _) as [H|H];[|discriminate].
intro E;injection E as <-.
destruct H as (curr & other & bp & len & H).
do 17 destruct H as [_ H];exact (proj1 H).
Qed.
Lemma installed_limits input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stack_removeProof.stack_heap_limit_ok (allocated_start input ms) (2097104,1944059904).
Proof.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
pose proof (opt_init_limits _ _ _ _ _ _ _ _ _ _ _ opt) as H.
rewrite installed_read_pointers in H.
assert (E:stack_removeProof.get_stack_heap_limit guest_heap_limit ((n2w sourceBase:word 64),(n2w stackStart,n2w ramEnd))=(2097104,1944059904)) by (vm_compute;reflexivity).
rewrite E in H.
unfold allocated_start,stack_removeProof.make_init_any;rewrite opt;exact H.
Qed.
End Qz26e.

Module Qz26f.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz26c.


Import Qz26d.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz26e.
Import PackedWordMemory BootstrapInstalledMemory.
Definition allocated_domain := stack_removeProof.addresses (n2w sourceBase:word 64) 3888119808.
Lemma reduced_when_initialized {a c F} gen mh bm dsp co j off k cd (s u v:stackSem.state a c F) :
stackSem.evaluate(stack_remove.init_code gen mh k,s)=(None,u) ->
stack_removeProof.make_init_opt gen mh bm dsp co j off k cd s=Some v ->
v=stack_removeProof.init_reduce gen j off k cd bm dsp co u.
Proof. intros E;unfold stack_removeProof.make_init_opt;rewrite E;destruct (classical_dec _);congruence. Qed.
Lemma installed_heap input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let s:=allocated_start input ms in
FLOOKUP (stackSem.store s) stackLang.CurrHeap=Some (Word (n2w sourceBase)) /\
stackSem.mdomain s=allocated_domain /\
stackSem.sh_mdomain s=stackSem.sh_mdomain (removed_start input ms) /\
(forall a, a IN allocated_domain -> stackSem.memory s a=stackSem.memory (removed_start input ms) a).
Proof.
intros s. set (s2:=removed_start input ms).
pose proof (named_discharge input ms) as HD.
pose proof (removed_memory_setup input ms R) as HP.
pose proof (pan_to_targetProof.init_code_pre_from_initialization _ _ _ _ _ _ _ _ _ _ _ HD HP) as Pre.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _ (conj HD HP)) as (v & opt & _).
destruct HD as (HEv & HOrc & HCo & HCd & Hsp8 & HOne & HSaved & HNoStack & HNoStore & HNoAlloc & HMaxHeap).
assert (CR:stack_removeProof.code_rel false (addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert (Err:lookup stack_remove.stack_err_lab (stackSem.code s2)=Some (stack_remove.halt_inst (n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof (stack_removeProof.init_code_thm guest_gen guest_heap_limit guest_frame_reg bitmaps 0 s2 false (addr_offset ac) (fromAList StackAllocation.allocated) stack_oracle (conj Pre (conj CR (conj HCo (conj HOrc (conj Err HMaxHeap)))))) as Facts.
fold s2 in Facts,opt.
destruct (stackSem.evaluate (stack_remove.init_code guest_gen guest_heap_limit guest_frame_reg,s2)) as [[res|] t] eqn:E;[contradiction|].
destruct Facts as ((w2 & w3 & w4 & R2 & A2 & O2 & R4 & A4 & L24 & O4 & O3 & R3) & Rel & F & Init & Md & Sh & Mem).
assert (ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn [THE wordSem.theWord] in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert (bound:=O3 ltac:(repeat split;vm_compute;reflexivity || discriminate)).
set (red:=stack_removeProof.init_reduce guest_gen false (addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) bitmaps 0 stack_oracle t).
assert (eqs:s=red).
{ unfold s,allocated_start,stack_removeProof.make_init_any. fold s2. rewrite opt.
exact (reduced_when_initialized _ _ _ _ _ _ _ _ _ _ _ _ E opt). }
fold red in Rel,Mem. rewrite eqs.
assert (dom:stackSem.mdomain red=allocated_domain).
{ unfold red,stack_removeProof.init_reduce; cbv zeta;cbn [stackSem.mdomain].
rewrite (stack_removeProof.FAPPLY_SOME _ _ _ O2),(stack_removeProof.FAPPLY_SOME _ _ _ bound).
cbn [wordSem.theWord]. unfold allocated_domain;f_equal;vm_compute;reflexivity. }
split.
- unfold stack_removeProof.state_rel in Rel. destruct Rel as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Curr & _).
rewrite <-Curr;exact O2.
- split;[exact dom|]. split;[symmetry;exact Sh|].
intros a H. symmetry;apply (proj1 (fun2set_eq _ _ _) Mem);rewrite dom;exact H.
Qed.
End Qz26f.

Module Qz270.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz26c.


Import Qz26d.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz26e.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz26f Qz24d Qz24e Qz24f Qz252.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Definition installed_pan_memory (addr:word 64) := panSem.Word (packedMemoryWord installedMemory addr).
Lemma installed_pan_agreement addr : ordinaryDomain addr -> sourceMemory addr=installed_pan_memory addr.
Proof.
intro H. pose proof (installed_ordinary_word addr H) as E.
change (Word (packedMemoryWord installedMemory addr)=crep_to_loopProof.wlab_wloc (sourceMemory addr)) in E.
symmetry;exact (f_equal pan_to_wordProof.wloc_wlab E).
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code (fromAList FrontendWords.words) (compiled_word_start input ms).
Lemma installed_crep_domain input : allocated_domain=crepSem.memaddrs (guest_crep_initial input installed_pan_memory).
Proof.
change (pan_globalsProof.addresses (n2w sourceBase) (3888119741+67) =
ordinaryDomain UNION pan_globalsProof.addresses (n2w heapEnd) globalsWords).
pose proof (pan_globalsProof.addresses_split (n2w sourceBase:word 64) 3888119741 67) as E.
assert (T:(n2w sourceBase+bytes_in_word*n2w 3888119741:word 64)%w=n2w heapEnd) by (vm_compute;reflexivity).
rewrite T in E;exact E.
Qed.
Lemma initial_fields {c F} co (s:stackSem.state 64 c F) :
let t:=guest_raw_input co s in
stackSem.mdomain t=stackSem.mdomain s /\ stackSem.sh_mdomain t=stackSem.sh_mdomain s /\
stackSem.memory t=stackSem.memory s /\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
crep_to_loopProof.mem_rel installed_pan_memory (wordSem.memory (unoptimized_word_start input ms))
(crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
Proof.
destruct (installed_heap input ms R) as (_ & _ & _ & M).
intros a H;rewrite <- installed_crep_domain in H.
change (packedWordMemory installedMemory a=stackSem.memory (guest_raw_input stack_oracle (allocated_start input ms)) a).
rewrite (proj1 (proj2 (proj2 (initial_fields stack_oracle (allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel
(guest_loop_initial input installed_pan_memory (wordSem.clock w) (wordSem.memory w)) w.
Proof.
intros w;apply (guest_word_state_rel _ _ _ (n2w 1944059904*bytes_in_word)%w).
all: pose proof (initial_fields stack_oracle (allocated_start input ms)) as (Md & Sd & Sm & St).
- change (stackSem.mdomain (guest_raw_input stack_oracle (allocated_start input ms))=crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
rewrite Md,(proj1 (proj2 (installed_heap input ms R)));apply installed_crep_domain.
- change (stackSem.sh_mdomain (guest_raw_input stack_oracle (allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1 (proj2 (proj2 (installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change (stackSem.be (compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps Qz23c.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps Qz23c.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End Qz270.

Module Qz271.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz26c.


Import Qz26d.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz26e.





Lemma optimized_memory_conventions :
code.no_install_code (fromAList WordPipeline.optimized) /\ code.no_alloc_code (fromAList WordPipeline.optimized).
Proof.
pose proof (pan_to_wordProof.first_compile_prog_all_distinct (ISA ac) sourceDeclarations source_distinct_names) as D.
pose proof (pan_to_wordProof.pan_to_word_compile_prog_no_alloc_code _ _ _ Frontend.frontend_eq) as A.
pose proof (pan_to_wordProof.pan_to_word_compile_prog_no_install_code _ _ _ Frontend.frontend_eq) as I.
pose proof (pan_to_wordProof.pan_to_word_compile_prog_no_mt_code _ _ _ Frontend.frontend_eq) as M.
change (is_true (ALL_DISTINCT (MAP FST (pan_to_word.compile_prog (ISA ac) sourceDeclarations)))) in D.
unfold ac in D;rewrite Frontend.frontend_eq in D.
destruct (word_to_word_compile_no_install_no_alloc _ _ _ _ _ (conj WordPipeline.word_pipeline_eq (conj D (conj M I)))) as [NI NA].
exact (conj NI (NA A)).
Qed.
Lemma word_results_agree {a c F} p (s:wordSem.state a c F) k j r q t u :
wordSem.evaluate (p,wordSem.set_clock k s)=(r,t) -> r<>Some wordSem.TimeOut ->
wordSem.evaluate (p,wordSem.set_clock j s)=(q,u) -> q<>Some wordSem.TimeOut -> r=q.
Proof.
intros E N E' N'. pose proof (clock.evaluate_add_clock j _ _ _ _ (conj E N)) as H.
pose proof (clock.evaluate_add_clock k _ _ _ _ (conj E' N')) as H'.
change (wordSem.evaluate(p,wordSem.set_clock (k+j) s)=(r,wordSem.set_clock (wordSem.clock t+j) t)) in H.
change (wordSem.evaluate(p,wordSem.set_clock (j+k) s)=(q,wordSem.set_clock (wordSem.clock u+k) u)) in H'.
rewrite N.add_comm in H';congruence.
Qed.
Lemma raw_stack_length {c F} co (s:stackSem.state 64 c F) :
LENGTH (stackSem.stack (guest_raw_input co s))=LENGTH (stackSem.stack s).
Proof. reflexivity. Qed.
Lemma call_limits_constant {c F} (s:wordSem.state 64 c F) start ck r t :
wordSem.evaluate (wordLang.Call None (Some start) [0] None,wordSem.set_clock ck s)=(r,t) ->
code.no_install_code (wordSem.code s) -> code.no_alloc_code (wordSem.code s) ->
wordSem.stack_limit t=wordSem.stack_limit s.
Proof.
intros HE NI NA.
refine (proj2 (evaluate_stack_size_limit_const_panLang _ (wordSem.set_clock ck s) r t
(conj HE (conj _ (conj NI (conj _ NA)))))).

all: unfold wordConvs.no_install,wordConvs.no_alloc; cbn [wordConvs.not_created_subprogs]; repeat split; try exact Logic.I; intros H; discriminate.
Qed.
Lemma finite_stack_max (m:option N) : is_true (backendProps.option_le m (Some 539)) -> exists n,m=Some n /\ n<=539.
Proof. destruct m as [n|];[intro H;exists n;split;[reflexivity|apply N.leb_le,H]|discriminate]. Qed.
Lemma installed_safe_for_space input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) k r u :
let w:=compiled_word_start input ms in
let call:=wordLang.Call None (Some bvl_to_bvi.InitGlobals_location) [0] None in
wordSem.evaluate (call,wordSem.set_clock k w)=(r,u) ->
r<>Some wordSem.Error -> r<>Some wordSem.TimeOut ->
wordSem.word_lang_safe_for_space w bvl_to_bvi.InitGlobals_location.
Proof.
intros w call E NE NT ck res t HE.
assert (good:res<>Some wordSem.Error).
{ intros ->;apply NE;eapply word_results_agree;[exact E|exact NT|exact HE|discriminate]. }
pose proof (word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location [0] (wordSem.set_clock ck w) res t (fromAList WordPipeline.optimized)
(conj HE (conj good (sptree.subspt_refl (fromAList WordPipeline.optimized))))) as HM.
destruct optimized_memory_conventions as [NI NA].
pose proof (call_limits_constant w _ ck _ _ HE NI NA) as C.
change (is_true (backendProps.option_le (wordSem.stack_max t)
(OPTION_MAP2 MAX (Some 1) (OPTION_MAP2 N.add (Some 1)
(word_depth.max_depth (wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location (fromAList WordPipeline.optimized))))))) in HM.
assert (frames : wordSem.state_stack_size w=word_to_stack.stack_frame_size (fst (snd Stack.stackResult))).
{ unfold w,compiled_word_start; eapply pan_to_targetProof.initial_stack_frames;[exact Stack.stackResult_eq|reflexivity]. }
rewrite frames,Maximum.maximum_eq in HM.
change (is_true (backendProps.option_le (wordSem.stack_max t) (Some 539))) in HM.
destruct (finite_stack_max _ HM) as (m & Em & Bm).
exists m;split;[exact Em|]. rewrite C.
change (m<=LENGTH(stackSem.stack (guest_raw_input stack_oracle (allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2 (proj2 (installed_limits input ms R))).
change (m<=2097104). clear -Bm;lia.
Qed.
End Qz271.

Module Qz272.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.

Import Qz252.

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
End Qz272.

Module Qz273.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.

Section GuestEntry.
Context {c ffi_t:Type}.

Theorem guest_flatten_entry (s1:stackSem.state 64 c ffi_t) r s2 t1 out :
code s1=fromAList StackNames.renamed ->
(forall i,FST(SND(compile_oracle s1 i))=[]) -> evaluate(Call None (inl 0) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc 0 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c ffi_t,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ ticks<=7313*clock s1+7312 /\ ticks-labSem.clock t2 <= 7313*(clock s1-clock s2)+7312.
Proof.
intros code_ok empty. apply (flatten_entry 7312 0 s1 r s2 t1 out).
split; [rewrite code_ok;apply flatten_lookup;exact renamed_segment_maximum|exact empty].
Qed.
End GuestEntry.
End Qz273.

Module Qz274.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.

Import Qz252.

Import Qz272 Qz273.
Lemma guest_stack_to_lab_budget {c F} (s:stackSem.state 64 c F) (t:labSem.state 64 c F) limit out :
code s=fromAList StackNames.renamed -> (forall i,FST(SND(compile_oracle s i))=[]) ->
state_rel s t -> loc_to_pc 0 0 (labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit /\ evaluate(Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ word_outcome wr out) ->
exists ticks u, labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
ticks<=7313*limit+7312 /\ ticks-labSem.clock u<=7313*limit+7312.
Proof.
intros cod empty related start (fuel & wr & v & bound & exec & result).
destruct (guest_flatten_entry (set_clock fuel s) _ v (labSem.set_clock fuel t) out cod empty exec
(state_rel_with_clock fuel s t related) start (word_flatten_finish (set_clock fuel s) wr out cod result))
as (ticks & u & run & trace & total & spent).
exists ticks,u. split;[exact run|].
change (ticks-labSem.clock u<=7313*(fuel-clock v)+7312) in spent. change (ticks<=7313*fuel+7312) in total. split;lia.
Qed.
End Qz274.

Module Qz275.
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

Import Qz242.

Import Qz243.
Import Qz24a Qz24e Qz20 Qz1e Qz23.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz251 Qz24f.



Import FrontendWords.
Import Qz252 Qz253.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz254 Qz25a Qz25f.



Import Qz260 Qz261.

Import stackSem.
Import Qz262 Qz264 Qz263 ExactAllocation.

Import Qz266 Qz239 Qz267 AllocationInit Qz269.



Import Qz26a Qz274.


Import Qz226.
Theorem guest_lab_for_input {c} co rename_oracle bm space nregs lens input mem
(w:wordSem.state 64 (N*c) HostMemory) (s:stackSem.state 64 c HostMemory) (lab:labSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
let oracle := (I ## (MAP (@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) rename_oracle s in
let before := stack_removeProof.make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList StackAllocation.allocated) removed in
let t:=guest_raw_input co before in
stack_to_labProof.state_rel s lab -> labSem.loc_to_pc 0 0 (labSem.code lab)=Some(labSem.pc lab) ->
(forall i,FST(SND(compile_oracle s i))=[]) ->
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList StackNames.renamed -> compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists ticks u, labSem.evaluate(labSem.set_clock ticks lab)=(targetSem.Halt out,u) /\
ticks<=7313*(114948*SUC(source_overhead+n)+1)+7312.
Proof.
intros allocated oracle removed before t related pc empty_s D P empty code_ok oracle_ok alloc store stack rel safe M memR init ret codeW stackW gc_ok cost src.
destruct (renamed_run_for_input co rename_oracle bm space nregs lens input mem w s out events n
D P empty code_ok oracle_ok alloc store stack rel safe M memR init ret codeW stackW gc_ok cost src)
as (fuel & wr & v & bound & exec & ans & obs).
destruct (guest_stack_to_lab_budget s lab _ out code_ok empty_s related pc
(ex_intro _ fuel (ex_intro _ wr (ex_intro _ v (conj bound (conj exec ans))))))
as (ticks & u & run & total & spent).
exists ticks,u;auto.
Qed.
End Qz275.

Module Qz276.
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
Import Qz228 Qz229 Qz22a Qz22b Qz22c Qz22d Qz22e.
Import Qz22f Qz230.


Import Qz231 Qz239.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23f Qz23d Qz23c.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz240 Qz241 Qz26a Qz26b.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz26c.


Import Qz26d.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz26e.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz26f Qz24d Qz24e Qz24f Qz252.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz270 Qz271 Qz218 Qz217 Qz208 Qz23 Qz20 Qz254 Qz275.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz226.
Import GasLimit.
Import SourceSemantics Observations.
Theorem reflected_input_certificate n :
(forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> input_entry_budget input out n) ->
Certificate (with_budget baselineSubmission (native_budget_from_attempt n)) (finite (native_budget_from_attempt n)).
Proof.
intros cost;apply finite_from_aligned_entry;[exact baseline_certificate|].
intros input gas out events src covered ms R.
specialize (cost input gas out events src covered).
set (w:=unoptimized_word_start input ms).
assert (ret:lookup 0 (wordSem.locals w)=Some (Loc 1 0)).
{ change (lookup 0 (insert 0 (@Loc 64 1 0) LN)=Some(Loc 1 0));rewrite lookup_insert; destruct (decide (0=0));congruence. }
assert (gc:word_simpProof.gc_fun_const_ok (wordSem.gc_fun w)).
{ change (@word_simpProof.gc_fun_const_ok 64 (word_gcFunctions.word_gc_fun guest_data_conf));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert (restored:wordSem.set_code (fromAList WordPipeline.optimized) w=compiled_word_start input ms) by reflexivity.
destruct (optimized_run_for_input input installed_pan_memory w out events n installed_pan_agreement
(installed_memory_relation input ms R) (installed_loop_relation input ms R) ret eq_refl eq_refl gc cost src)
as (k & r & u & bound & E & outcome & trace).
rewrite restored in E.
assert (safe:wordSem.word_lang_safe_for_space (compiled_word_start input ms) bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
apply (guest_lab_for_input stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs [] input installed_pan_memory w
(named_start input ms) (guest_lab_start input ms) out events n).
- apply named_start_related.
- apply named_entry_location.
- reflexivity.
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- change (state_rel.state_rel ac CompilerConfig.regs 0 0 (wordSem.set_code (fromAList WordPipeline.optimized) w) (compiled_stack_start input ms) [] 0).
exact (eq_ind_r (fun a=>state_rel.state_rel ac CompilerConfig.regs 0 0 a (compiled_stack_start input ms) [] 0) (installed_word_stack_relation input ms R) restored).
- exact (eq_ind_r (fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location) safe restored).
- exact installed_pan_agreement.
- exact (installed_memory_relation input ms R).
- exact (installed_loop_relation input ms R).
- exact ret.
- reflexivity.
- reflexivity.
- exact gc.
- exact cost.
- exact src.
Qed.
End Qz276.

Module Qz277.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qz224 Qz225 Qz227 Qz10 Qzc Qz1e Qz226 Qz23 Qz5 Qz218 Qz276 Qz208.
Open Scope N_scope.

Example entry_rate : valid entry_call=true.
Proof. vm_compute;reflexivity. Qed.
Definition half_native work:=native_budget_from_attempt (work/2-source_overhead).
Theorem half_entry_budget input out budget :
input_work_budget input out budget ->
input_entry_budget input out (budget/2-source_overhead).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(source_work_total statement_steps entry_call (set_clock k s0)) as [n W].
pose proof(bounded _ _ _ _ _ _ D I E O W) as Price.
assert(M:panSem.code (set_clock k s0)=guest_table) by exact(evaluate_decls_functions _ _ _ I).
pose proof(priced_work_clock entry_call (set_clock k s0) n entry_rate M W) as C.
rewrite E in C;change(2*k+surplus entry_call<=n+2*clock t) in C;lia.
Qed.
Theorem half_native_certificate work :
(forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> input_work_budget input out work) ->
Certificate (with_budget baselineSubmission (half_native work)) (finite (half_native work)).
Proof.
intro bound;apply reflected_input_certificate;intros input gas out events E O;
apply half_entry_budget;exact(bound input gas out events E O).
Qed.
End Qz277.

Module Qz278.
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
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qzc8 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz81 Qz219 Qz204 Qz221.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz207 Qz222 Qz223 Qz277 Qz227 Qz226 Qz1e Qz23 Qz218 Qz208.
Definition attempt_entry_grade n:=1+main_body_price merkle_segment_price (n+119).
Lemma entry_shared_decls {F} ds (s t:state 64 F):
evaluate_decls s ds=Some t ->sh_memaddrs t=sh_memaddrs s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Lemma installed_entry_grade {F} (s:state 64 F) n:
mapped s ->sh_memaddrs s=sharedDomain ->
reached_budget Qz1e.entry_call s (function_body guestFn_run_attempt) n ->
Qzcb.work_at s Qz1e.entry_call (attempt_entry_grade n).
Proof.
intros M D A r t k.
pose proof(main_reached_work Qz1e.entry_call s merkle_segment_price (n+119) D
(everywhere_reached _ _ _ _ merkle_segments_work) (wrapper_chain_work _ _ _ A)) as Main.
pose proof(reached_quote_with_loops Qz1e.entry_call s (fun _ _=>None)
(only_call(strlit "main")(main_body_price merkle_segment_price (n+119)))) as Lift.
refine (Lift _ Qz1e.entry_call (attempt_entry_grade n) Logic.I eq_refl s r t k (reached_root _ _) M).
- intros f args p sh price Decl Q;unfold only_call in Q;destruct(bool_decide _) eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as <-.
assert(L:FLOOKUP guest_table(strlit "main")=Some([], (function_body guestFn_main,One))) by (vm_compute;reflexivity).
rewrite L in Decl;injection Decl as _ <- _;exact Main.
Qed.
Definition attempt_on_input input out n:=
forall ctxt s0 k res t,decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1e.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->
reached_budget Qz1e.entry_call (set_clock k s0) (function_body guestFn_run_attempt) n.
Local Opaque guestAst panSem.evaluate evaluate_decls.
Theorem installed_attempt_budget input out n:attempt_on_input input out n ->input_work_budget input out (attempt_entry_grade n).
Proof.
intros Paid ctxt s0 k res t j C D E O W.
assert(Map:mapped (set_clock k s0)) by (split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Sh:sh_memaddrs(set_clock k s0)=sharedDomain) by (exact(entry_shared_decls guestAst _ s0 D)).
specialize(Paid ctxt s0 k res t C D E O).
exact(installed_entry_grade (set_clock k s0) n Map Sh Paid res t j E ltac:(intros ->;exact O) W).
Qed.
Definition installed_attempt_score n:=half_native(attempt_entry_grade n).



Lemma attempt_entry_fixed n:attempt_entry_grade n=22458922263242634874929693899028352655613033057926483+n.
Proof.
unfold attempt_entry_grade,main_body_price,startup_fine_price,main_tail_fixed;rewrite merkle_segments_checked;lia.
Qed.
End Qz278.

Module Qz279.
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
Theorem indexed_byte_window_fine {F} name key rhs body b :
nested_stride name body=Some 0 -> nested_stride key body=Some 1 ->
(forall (s t:state 64 F),mapped s -> evaluate(body,s)=(None,t) ->
exists v,eval s (LoadByte(indexed_address name key 1))=Some v) ->
@fine_budget F statement_steps body b ->
let p:=While (Cmp Lower (Var Local key) rhs) body in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+b)*window_budget 1).
Proof.
intros frame step inside price p s r t k M E nt W.
set (rank:=fun st:state 64 F=>1+match eval st (indexed_address name key 1) with Some(Val(Word w))=>arena_rank w 1|_=>0 end).
unfold p in *;clear p.
set (g:=Cmp Lower (Var Local key) rhs:exp 64) in *.
assert (cost:k<=statement_steps (While g body)+(statement_steps (While g body)+b)*rank s).
{ eapply (ranked_fine_work statement_steps g body (fun st j=>mapped st /\ j=rank st) b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u [Map ->] G nz clk B good.
destruct (lower_true _ _ _ _ G nz) as (i & up & I & U & L).
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta.
split;[intros h H;exact (price (dec_clock st) _ _ h Map B good H)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia|contradiction].
destruct (inside (dec_clock st) u Map B) as (val & Read).
destruct (loaded_inside true _ (dec_clock st) _ (proj2 Map) Read) as (w & A & valid).
destruct (indexed_inputs _ _ _ _ _ A) as (p & idx & P & Idx & Eq);injection Eq as ->.
change (has_word st key idx) in Idx;unfold has_word in Idx,I;rewrite I in Idx;injection Idx as <-.
pose proof(nested_stride_sound _ _ _ frame (dec_clock st) p P) as same;rewrite B,(proj1 WORD_ADD_0) in same.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite (indexed_eval u name key p _ 1 same delta),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold window_budget.
destruct(eval s _) as [[[w]| | ]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End Qz279.

Module Qz27a.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz279 Qz41 Qz6e Qz80 Qz7f Qz3 Qz5 Qzc Qz10 Qz18 Qz16.
Open Scope N_scope.
Lemma length_loop_reads {F} (s t:state 64 F): evaluate(snd length_loop,s)=(None,t) ->
exists v,eval s (LoadByte(indexed_address (strlit "p") (strlit "i") 1))=Some v.
Proof.
set (ld:=LoadByte(indexed_address (strlit "p") (strlit "i") 1)).
set (sh:=panLang.Shift ast.Lsl (Var Local (strlit "v")) (Const(n2w 8)):exp 64).
destruct(eval s ld) eqn:L;[eauto|].
intro Run;change (evaluate(Seq (Assign Local (strlit "v") (Op Or [sh;ld])) (Assign Local (strlit "i") (Op Add [Var Local (strlit "i");Const(n2w 1)])),s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body] in Run.
assert(B:eval s (Op Or [sh;ld])=None) by (cbn [eval extra.OPT_MMAP];destruct(eval s sh);now rewrite ?L).
rewrite B in Run;discriminate.
Qed.
Definition length_window_extra callee g b:=option_map (fun price=>(statement_steps(While g b)+price)*window_budget 1) (normal_quote callee b).
Lemma length_window_price {F} callee n: @normal_env F callee ->
normal_quote_using (length_window_extra callee) callee (function_body guestFn_rlp_read_length)=Some n ->
@fine_budget F statement_steps (function_body guestFn_rlp_read_length) n.
Proof.
intro Env;apply normal_quote_using_sound;[exact Env|].
cbn [function_body guestFn_rlp_read_length body loop_obligations];repeat split.
intros extra Q;unfold length_window_extra in Q.
change (option_map (fun price=>(statement_steps(While (fst length_loop) (snd length_loop))+price)*window_budget 1) (normal_quote callee (snd length_loop))=Some extra) in Q.
destruct(normal_quote callee (snd length_loop)) as [b|] eqn:Quote;[|discriminate];injection Q as <-.
apply (@indexed_byte_window_fine F (strlit "p") (strlit "i") (Var Local(strlit "n")) (snd length_loop) b);[reflexivity|reflexivity|intros;eapply length_loop_reads;eassumption|].
exact(normal_quote_sound _ Env _ _ Quote).
Qed.
End Qz27a.

Module Qz27b.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz27a Qz56 Qzc8 Qzc7 Qzb7 Qz80 Qz201 Qz200 Qzb Qzcf Qz5 Qz3 Qz7f Qzc.
Open Scope N_scope.
Definition install_length (m:summary_map):=match normal_quote_using (length_window_extra (normal_lookup m))
(normal_lookup m) (function_body guestFn_rlp_read_length) with
|Some price=>m |+ (strlit "rlp_read_length",price) |None=>m end.
Lemma install_length_sound {F} m:@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (install_length m)).
Proof.
intro Env;unfold install_length;destruct(normal_quote_using _ _ _) as [n|] eqn:Q;[|exact Env].
exact(put_body_bound m _ _ _ _ n Env read_length_lookup (length_window_price _ _ Env Q)).
Qed.
Local Opaque guest_table traversal_quote normal_lookup.
Definition reprice_traversal (m:summary_map) f:summary_map:=
match FLOOKUP guest_table f with Some(args,(p,_))=>
match traversal_quote f args (normal_lookup m) p with
|Some n=>m |+ (f,n)|None=>m end |None=>m end.
Lemma reprice_traversal_sound {F} m f: @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (reprice_traversal m f)).
Proof.
intro Env;unfold reprice_traversal;destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|exact Env].
destruct(traversal_quote f ps _ p) as [n|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps p sh n Env D (traversal_quote_sound _ _ _ _ _ _ Env D Q)).
Qed.
Definition length_callers:=map strlit ["rlp_item_header";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";
"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";
"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item"].
Definition length_decoder_table:=fold_left reprice_decoder bounded_decoders
(fold_left reprice_traversal length_callers (install_length decoder_table)).
Local Opaque install_length reprice_traversal reprice_decoder decoder_table.
Lemma length_decoder_table_sound {F}:@normal_env F (normal_lookup length_decoder_table).
Proof.
apply(fold_selected reprice_decoder (fun m=>@normal_env F (normal_lookup m)) bounded_decoders (@reprice_decoder_sound F));
[intros;assumption|].
apply(fold_selected reprice_traversal (fun m=>@normal_env F (normal_lookup m)) length_callers);
[intros;apply reprice_traversal_sound;assumption|intros;assumption|apply install_length_sound,decoder_table_sound].
Qed.
Definition mapped_decoder_price:=5760375972377554782940392174565145127918624695372098818900296729599450.
Example mapped_decoder_checked:normal_lookup length_decoder_table (strlit "decode_transaction")=Some mapped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Theorem mapped_decoder_budget {F}:@fine_budget F statement_steps (function_body guestFn_decode_transaction) mapped_decoder_price.
Proof.
eapply(@length_decoder_table_sound F (strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)] _ One);
[vm_compute;reflexivity|exact mapped_decoder_checked].
Qed.
End Qz27b.

Module Qz27c.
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

Import Qz5e Qz7f Qzc.
Lemma indexed_fine_window {F} guard body base key scale stride byte b :
head_read body=Some(byte,indexed_address base key scale) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @fine_budget F statement_steps body b ->
let cost:=statement_steps (While guard body) in @fine_budget F statement_steps (While guard body) (cost+(cost+b)*window_budget (stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set (rank:=fun st:state 64 F=>1+index_rank base key scale stride st).
assert (bound:h<=cost+(cost+b)*rank s).
{ eapply (ranked_fine_work statement_steps guard body (fun st k=>mapped st /\ k=rank st) b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u [Map ->] G nz clk B nt.
split;[intros j;exact (price (dec_clock st) res u j Map B nt)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
all: destruct (head_read_active _ _ _ _ _ _ read B ltac:(auto)) as [val V];
destruct (loaded_inside _ _ (dec_clock st) _ (proj2 Map) V) as (w & A & inside);
destruct (indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
- pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta;exact (False_ind _ delta).
- pose proof (nested_stride_sound _ _ _ base_fixed (dec_clock st) p P) as p';rewrite B,(proj1 WORD_ADD_0) in p'.
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as i';rewrite B in i'.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ scale p' i'),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;assumption.
}
unfold rank,index_rank in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import string.
Import mlstring.
Import Ast.
Import Qz3 Qz5 Qzc7 Qzb7 Qz27b Qz80.
Definition versioned_program:=function_body guestFn_is_valid_versioned_hashes.
Definition versioned_loop_parts:=match versioned_program with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While g b) _)))))))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition versioned_table:=add_normal length_decoder_table (strlit "tx_is_blob").
Definition versioned_row_quote:=counted_quote (normal_lookup versioned_table) 1 (snd versioned_loop_parts).
Definition versioned_row_price:=5760375972377554782940392174565145128012725467914448658134553160905133.
Example versioned_row_checked:versioned_row_quote=Some versioned_row_price.
Proof. vm_compute;reflexivity. Qed.
Lemma versioned_price_env {F}:@normal_env F (normal_lookup versioned_table).
Proof. exact(add_normal_sound _ _ (@length_decoder_table_sound F)). Qed.
Local Opaque versioned_table normal_lookup.
Lemma versioned_row_sound {F}:@fine_budget F statement_steps (snd versioned_loop_parts) versioned_row_price.
Proof.
exact(counted_quote_sound _ 1 versioned_price_env _ _ versioned_row_checked).
Qed.
Definition versioned_extra (g:exp 64)(b:prog 64):=Some((statement_steps(While g b)+versioned_row_price)*window_budget 16).
Definition versioned_scan_quote:=normal_quote_using versioned_extra (fun _=>None) versioned_program.
Lemma versioned_scan_sound {F} n:versioned_scan_quote=Some n ->@fine_budget F statement_steps versioned_program n.
Proof.
intro Q;refine(@normal_quote_using_sound F versioned_extra (fun _=>None) _ versioned_program n _ Q);[intros f args p sh k D H;discriminate H|].
unfold versioned_program,function_body;cbn [guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra [= <-];exact(@indexed_fine_window F (fst versioned_loop_parts) (snd versioned_loop_parts) (strlit "txs") (strlit "i") 16 1 false versioned_row_price eq_refl eq_refl eq_refl ltac:(split;reflexivity || discriminate) (@versioned_row_sound F)).
Qed.
Definition versioned_scan_price:=11198515775532184686996086594514917693225842687524903165283631176766436040362507.
Example versioned_scan_checked:versioned_scan_quote=Some versioned_scan_price.
Proof. vm_compute;reflexivity. Qed.
End Qz27c.

Module Qz27d.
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
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

(** Symbolic quotes retain the names of reached callees with a supplied price.
    Branches with fixed costs use their maximum. *)
Definition open_cost:Type:=(N*list mlstring)%type.
Definition static_cost (n:N):open_cost:=(n,[]).
Definition add_open (x y:open_cost):open_cost:=(fst x+fst y,snd x++snd y).
Definition max_static (x y:open_cost):option open_cost:=match snd x,snd y with
|[],[]=>Some(static_cost(N.max(fst x)(fst y)))|_,_=>None end.
Definition join_open op (x y:option open_cost):option open_cost:=
match x,y with Some a,Some b=>op a b|_,_=>None end.
Definition sum_open:=join_open(fun a b=>Some(add_open a b)).
Definition prefix_open n:=option_map(fun x:open_cost=>(n+fst x,snd x)).
Fixpoint fine_open_quote (env:mlstring->option open_cost) (p:prog 64):option open_cost:=
prefix_open (statement_steps p) (match p with
|Dec _ _ _ q=>fine_open_quote env q
|Seq a b=>sum_open (fine_open_quote env a)(fine_open_quote env b)
|If _ a b=>join_open max_static (fine_open_quote env a)(fine_open_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q)))) f _=>sum_open (env f)(fine_open_quote env q)
|panLang.Call _ f _=>env f
|While g b=>option_map static_cost (loop_extra_price statement_steps g b)
|_=>Some(static_cost 0) end).
Definition open_value (prices:mlstring->N) (x:open_cost):=fst x+fold_right N.add 0 (map prices(snd x)).
Definition quoted_by prices (x:option open_cost)(y:option N):=forall t,x=Some t ->y=Some(open_value prices t).
Lemma static_quoted prices v:quoted_by prices(option_map static_cost v)v.
Proof. destruct v as [n|];intros x;[intros [= <-];unfold open_value,static_cost;cbn;rewrite N.add_0_r;reflexivity|discriminate]. Qed.
Lemma prefix_quoted prices n a b:quoted_by prices a b ->quoted_by prices (prefix_open n a)(prefix_grade n b).
Proof.
intros A;destruct a as [x|];intros t;[|discriminate];intros [= <-];rewrite(A _ eq_refl);unfold prefix_grade,open_value;cbn [option_map fst snd];f_equal;lia.
Qed.
Lemma open_value_add prices x y:open_value prices(add_open x y)=open_value prices x+open_value prices y.
Proof.
destruct x as [a xs],y as [b ys];unfold open_value,add_open;cbn [fst snd];rewrite map_app,fold_right_app.
assert(Sum:forall l z,fold_right N.add z l=fold_right N.add 0 l+z) by (induction l;intros z;cbn;[lia|rewrite IHl;lia]).
rewrite Sum;lia.
Qed.
Lemma sum_quoted prices a b c d:quoted_by prices a c ->quoted_by prices b d ->quoted_by prices(sum_open a b)(sum_grades c d).
Proof.
intros A B;destruct a as [x|],b as [y|];intros t Q;try discriminate Q;injection Q as <-.
rewrite(A _ eq_refl),(B _ eq_refl),open_value_add;reflexivity.
Qed.
Lemma max_quoted prices a b c d:quoted_by prices a c ->quoted_by prices b d ->quoted_by prices(join_open max_static a b)(both_cost N.max c d).
Proof.
intros A B;destruct a as [[x xs]|],b as [[y ys]|];intros t Q;try discriminate Q.
destruct xs,ys;try discriminate Q;injection Q as <-;rewrite(A _ eq_refl),(B _ eq_refl).
unfold open_value,static_cost;cbn [fst snd map fold_right both_cost];rewrite !N.add_0_r;reflexivity.
Qed.
Theorem fine_open_correct prices env callee:(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (fine_open_quote env p)(normal_quote callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply prefix_quoted;try solve[exact(static_quoted prices (Some 0))|apply static_quoted|apply IH|apply sum_quoted;apply IH|apply max_quoted;apply IH|apply sum_quoted;[apply Calls|apply IH]].
destruct o as [[dst [[tag [key h]]|]]|];try apply Calls;apply sum_quoted;[apply Calls|apply IH].
Qed.
End Qz27d.

Module Qz27e.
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
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Definition attempt_ticks:=header_costs |+ (strlit "validate_headers",validate_headers_ticks)
.
Lemma attempt_ticks_sound {F}:@term_sound F attempt_ticks.
Proof.
unfold attempt_ticks;apply put_term;[exact header_costs_sound|exact validate_headers_budget].
Qed.
Definition routine_price table f:=match FLOOKUP guest_table f,FLOOKUP table f with
|Some(args,(p,sh)),Some ticks=>if ALL_DISTINCT(List.map fst args) then Some(segment_price p ticks) else None
|_,_=>None end.
Lemma routine_price_sound {F} table:@term_sound F table ->@normal_env F (routine_price table).
Proof.
intros Env f args p sh n Decl;unfold routine_price;rewrite Decl;destruct(FLOOKUP table f) as [ticks|] eqn:T;[|discriminate].
destruct(ALL_DISTINCT _) eqn:Ok;[|discriminate];intros [= <-];exact(tick_callee_work f args p sh ticks Decl Ok (Env _ _ T)).
Qed.
Definition validation_deps:=List.map strlit ["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"u256_gt";"udiv";"calculate_excess_blob_gas";"check_gas_limit";"u256_sub";"calculate_base_fee_per_gas";"u256_eq";"memeq";"heap_mark";"alloc";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"heap_release";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"bit_length64";"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";"encode_header";"header_hash";"validate_header"].
Definition validation_prices:=fold_left add_with_ticks validation_deps entry_prices.
Definition validation_prices_sound {F}:@normal_env F (normal_lookup validation_prices):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) validation_deps
(fun a b H _=>add_with_ticks_sound a b H) validation_deps entry_prices (fun b H=>H) entry_prices_sound.
Definition attempt_fixed_prices f:=match normal_lookup validation_prices f with
|Some fine=>match routine_price attempt_ticks f with Some fallback=>Some(N.min fine fallback)|None=>Some fine end
|None=>routine_price attempt_ticks f end.
Lemma attempt_fixed_sound {F}:@normal_env F attempt_fixed_prices.
Proof.
intros f args p sh n D;unfold attempt_fixed_prices;pose proof(@routine_price_sound F _ attempt_ticks_sound) as Env.
destruct(normal_lookup validation_prices f) as [a|] eqn:A;[|exact(Env _ _ _ _ _ D)].
destruct(routine_price _ f) as [b|] eqn:B;[|intros [= <-];exact(validation_prices_sound _ _ _ _ _ D A)].
intros [= <-] s r t k M E Good W;apply N.min_glb;[exact(validation_prices_sound _ _ _ _ _ D A s r t k M E Good W)|exact(Env _ _ _ _ _ D B s r t k M E Good W)].
Qed.
Import Qz27c.




Import Qz27d.
Definition pending_price (si ph eb:N) f:=
if bool_decide(f=strlit "execute_block") then eb else
if bool_decide(f=strlit "payload_header") then ph else si.


Definition fixed_attempt_work:=358531296895923429249071799423985120077309291951829286287985426715806731383808634138.






Example attempt_decls:
FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)) /\
FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(function_body guestFn_payload_header,One)) /\
FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(function_body guestFn_execute_block,One)) /\
FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(versioned_program,One)).
Proof. vm_compute;repeat split. Qed.
Local Opaque guest_table attempt_fixed_prices fixed_attempt_work.
End Qz27e.

Module Qz27f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c.
Import Qz98 Qz64 Qzac Qzb1 Qzad Qza7 Qz65 Qz66 Qz60 Qza8 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qz20 Qz21 Qz38 Qz96.
Definition scoped_budget {F} (need:bool) p n := forall (s:state 64 F) r t,
mapped s -> (need=true -> guest_arenas s) -> evaluate(p,s)=(r,t) -> r<>Some TimeOut -> clock s<=n+clock t.
Definition arena_callee {F} f n := forall (args:list (panSem.v 64)) p ls sh,lookup_code guest_table f args=Some(p,(ls,sh)) ->
@scoped_budget F true p n.

Lemma ordinary_budget {F} need p n : @terminating_budget F p n -> @scoped_budget F need p n.
Proof. intros P s r t M _;apply P,M. Qed.
Lemma ordinary_callee {F} f n : @terminating_callee F f n -> @arena_callee F f n.
Proof. intros P args p ls sh L;apply ordinary_budget,(P _ _ _ _ L). Qed.
Lemma arena_lookup {F} f args p shape n :
FLOOKUP guest_table f=Some(args,(p,shape)) -> @scoped_budget F true p n -> @arena_callee F f n.
Proof. intros D B vs body ls sh L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-;exact B|discriminate L]. Qed.
Lemma scoped_decl {F} need key sh e p n : @scoped_budget F need p n -> @scoped_budget F need (Dec key sh e p) n.

Proof. intros P s r t M A E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s e); [|injection E as <- <-; lia]. destruct (bool_decide _); [|injection E as <- <-; lia].
destruct (evaluate (p,_)) as [o u] eqn:L. injection E as <- <-. match type of L with evaluate (_,?entry) = _ => exact (P entry _ _ M A L good) end.
Qed.
Lemma scoped_seq {F} need p q m n :
@scoped_budget F true p m -> @scoped_budget F need q n ->
(need=true -> forall (s t:state 64 F),mapped s -> guest_arenas s -> evaluate(p,s)=(None,t) -> guest_arenas t) ->
@scoped_budget F true (Seq p q) (m+n).
Proof.
intros P Q Keep s r t M A E good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[exit|] u] eqn:L.
- injection E as <- <-;specialize (P _ _ _ M A L good);lia.
- specialize (P _ _ _ M A L ltac:(discriminate));specialize (Q _ _ _ (mapped_preserved _ _ _ _ L M) (fun H=>Keep H s u M (A eq_refl) L) E good);lia.
Qed.
Lemma scoped_bind {F} need key shape f args tail m n :
@arena_callee F f m -> @scoped_budget F need tail n ->
(need=true -> @frame_call F f) -> @scoped_budget F true (DecCall key shape f args tail) (1+m+n).
Proof.
intros P Q Keep s r t M Arena E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M Arena A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [|injection E as <- <-; lia].
destruct res; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (tail,?u')] => destruct (evaluate (tail,u')) as [ret st] eqn:B end.
injection E as <- <-.
assert (Pres:need=true -> guest_arenas u).
{ intro Needed;destruct (Arena eq_refl) as (hp & fp & sp & Ptr & Ord).
assert (Fr:framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact Ord|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (Keep Needed _ _ _ _ L _ _ _ _ _ _ _ Fr A) as (_ & Ot & Pt & _);exists hp,fp,sp;auto. }
match type of B with evaluate(_,?entry)=_=>specialize (Q entry _ _ (mapped_preserved _ _ _ _ A M) Pres B good) end.
cbn [clock set_var set_locals] in *; lia.
Qed.
Lemma scoped_caught {F} dest tag slot handler f args m n :
@arena_callee F f m -> @terminating_budget F handler n ->
@scoped_budget F true (panLang.Call (Some(dest,Some(tag,(slot,handler)))) f args) (1+m+n).
Proof.
intros P H s r t M Arena E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M Arena A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [destruct res|]; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
- destruct (negb _); [injection E as <- <-; lia|]. destruct dest as [[kind key]|]; [|injection E as <- <-; cbn [clock set_locals]; lia].
destruct (is_valid_value _ _ _ _); [destruct kind|]; injection E as <- <-; cbn [clock set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
- destruct (bool_decide _); [|injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (FLOOKUP _ _) as [shape|]; [|injection E as <- <-; lia]. destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (handler,?u')] => specialize (H u' _ _ (mapped_preserved _ _ _ _ A M) E good) end.
cbn [clock set_var set_locals upd_locals] in H; lia.
Qed.
End Qz27f.
