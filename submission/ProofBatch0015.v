From Candidate Require Import ProofBatch0007.
From Galette Require Base Classical.
From Stdlib Require Setoid.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require backend_common labLang stack_to_lab stackLang wordLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi backend lab_filter lab_to_target word_to_word.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps wordSem targetSem backendProps stackSem stackProps targetProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof backendProof.
From InitE.Compilation Require StackNames Sections StackAllocation CompilerConfig StackRemoval Frontend WordPipeline Stack RawCalls Target Complete ConcreteCertificate.
From InitE.InitE Require BaselineCompiler SourceDeclarations SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel Challenge NatE Parameters SourceSemantics Observations MachineInterference BaselineArtifactLayout.
From InitE.Target Require RegisterNameFacts Configuration ReducedTypes.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.relation Require relation.
From Galette.HOL.src.string Require string.
From Galette.cakeml.semantics.proofs Require evaluateProps semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From Galette.cakeml.pancake.proofs Require pan_to_targetProof loop_liveProof crep_arithProof crep_to_loopProof.
From Galette.cakeml.pancake Require pan_to_word pan_common crepLang loopLang crep_to_loop.
From InitE.Baseline Require Submission SubmissionFacts Artifacts Metadata NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation HeaderInstallation BitmapSeparation ArtifactFacts.
From InitE.Guest Require GasLimit HostMemory.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps.

Module Qz1e0.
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

(** The simulation cases adapt stack_to_labProof's fc_* proofs.
    This quantitative form of Galette's flatten simulation checks each cost witness. On halting paths,
    the remaining Stack clock is available for the final Lab cost bound. *)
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

Lemma flat_Tick s : flat_price 1 (Tick, s).
Proof.
fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc. pose proof (sr_failed _ _ Hs) as Hf.
destruct (clock s =? 0) eqn:Ec; injection He as <- <-.
- apply N.eqb_eq in Ec. exists 1, (inc_pc t1). split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post. cbn [halt_view OPTION_MAP result_view].
post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1. rewrite (lev_inst _ asm.Skip [] 0); [|cbn; lia|eassumption].
cbn [asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
f_equal. cbn. f_equal. lia.
+ split; [|cbn; lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
- apply N.eqb_neq in Ec. exists 0, (inc_pc (labSem.dec_clock t1)). split; [lia|]. split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post.
cbn [halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1. rewrite (lev_inst _ asm.Skip [] 0); [|cbn; lia|eassumption].
cbn [asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
change (labSem.set_clock (labSem.clock (inc_pc (labSem.dec_clock t1)) + ck1) (inc_pc (labSem.dec_clock t1)))
with (labSem.set_clock (labSem.clock t1 - 1 + ck1) (inc_pc t1)).
f_equal. f_equal. lia.
+ split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), state_rel_dec_clock, Hs.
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

Lemma flat_Seq c1 c2 m b s :
flat_price m (c1,s) -> (forall u : stackSem.state a c ffi_t, flat_price b (c2,u)) ->
flat_price (m+b) (Seq c1 c2,s).
Proof.
intros first second. fc_intro. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He.
destruct (evaluate (c1, s)) as [res1 s1] eqn:E1.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [flatten] in Hci.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (Hci1 : code_installed (pc t1) (append xs) (labSem.code t1) /\
code_installed (pc t1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH (FILTER (negb ∘ is_Label) (append (FST (if t then
(Append (Append xs (List [Label n 1 0])) ys, (nr1 || nr2, m2))
else (Append xs ys, (nr1 || nr2, m2)))))) =
LENGTH (FILTER (negb ∘ is_Label) (append xs)) + LENGTH (FILTER (negb ∘ is_Label) (append ys))).
{ destruct t; cbn [FST fst] in Hci |- *; rewrite ?append_Append, ?append_List in Hci |- *;
rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
apply code_installed_append_imp in Hci as [Hx Hy]; (split; [exact Hx|]);
[cbn [code_installed is_Label] in Hy; destruct Hy as [_ Hy]|];
(split; [exact Hy|]); rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|]; reflexivity. }
destruct Hci1 as (Hx & Hy & Hlen).
destruct res1 as [x|].
- injection He as <- <-.
destruct (first false (SOME x) s1 n l cs bs t1 E1 Hr Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (ck & t2 & B & remain & Hp).
exists ck, t2. split; [lia|]. split; [exact remain|]. cbn [fst snd] in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct (first false NONE s1 n l cs bs t1 E1 ltac:(discriminate) Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (ck & t2 & B & remain & Hp1).
cbn [fst snd] in Hp1. rewrite F1 in Hp1. cbn [FST fst] in Hp1. pose proof Hp1 as Hp1'.
cbn [fc_post halt_view OPTION_MAP] in Hp1'.
destruct Hp1' as (_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
assert (Hci2 : code_installed (pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact (code_installed_isPREFIX _ _ _ _ (conj Hy Hpre)). }
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) (cs ++ bs ++ [0])).
{ exact (every_is_some_loc_to_pc_prefix n _ _ _ (conj Hev Hpre)). }
rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct (second s1 false r s2 n m1 cs bs t2 He Hr Hs1 Hca2 ltac:(cbn [fst snd]; rewrite F2; exact Hci2) Hev2)
as (ck' & t3 & B2 & remain2 & Hp2).
cbn [fst snd] in Hp2. rewrite F2 in Hp2. cbn [FST fst] in Hp2.
exists (ck + ck'), t3. split; [lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn [fst flatten]. rewrite F1, F2. exact Hlen.
Qed.

Definition branch_cost (x y : prog a) (left right : N) :=
N.max left right + if is_Skip x then (if is_Skip y then 0 else 1)
else (if is_Skip y then 1 else 2).

Lemma flat_If cmp r1 ri c1 c2 m k s :
flat_price m (c1,s) -> flat_price k (c2,s) ->
flat_price (branch_cost c1 c2 m k) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. fc_intro. unfold branch_cost.
pose proof (N.le_max_l m k). pose proof (N.le_max_r m k). rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var r1 s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm ri s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Eb; [|injection He as <- <-; congruence].
assert (Rx : read_reg r1 t1 = x) by (unfold get_var in Ex; exact (sr_regs _ _ _ _ Hs Ex)).
assert (Ry : reg_imm ri t1 = y) by exact (state_rel_get_var_imm _ _ _ _ (conj Hs Ey)).
assert (Ecmp : wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME b) by (rewrite Rx, Ry; exact Eb).
assert (Encmp : wordSem.word_cmp (negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME (negb b))
by (rewrite word_cmp_negate, Ecmp; reflexivity).
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [fst flatten] in Hci |- *.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (IH1 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append xs) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c1, s) = (r, s2) ->
exists ck t2, ck <= m /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append xs) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (first false r s2 n l cs bs t1' Hev1 Hr Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca1)
ltac:(cbn [fst]; rewrite F1; exact Hc') Hv') as (ck & t2 & bound & remaining & Hp).
cbn [fst] in Hp. rewrite F1 in Hp. exists ck,t2; auto. }
assert (IH2 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append ys) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c2, s) = (r, s2) ->
exists ck t2, ck <= k /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append ys) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (second false r s2 n m1 cs bs t1' Hev1 Hr Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca2)
ltac:(cbn [fst]; rewrite F2; exact Hc') Hv') as (ck & t2 & bound & remaining & Hp).
cbn [fst] in Hp. rewrite F2 in Hp. exists ck,t2; auto. }
clear first second.
destruct (is_Skip c1) eqn:S1, (is_Skip c2) eqn:S2; cbn [andb FST fst] in Hci |- *.
- (* both Skip *)
apply is_Skip_true in S1, S2; subst c1 c2.
destruct b; rewrite evaluate_Skip in He; injection He as <- <-.
all: exists 0, t1; split; [lia|]; split; [intros bad; contradiction bad; reflexivity|]; rewrite append_List; exact (post_refl _ _ _ _ _ Hs).
- (* c1 = Skip *)
apply is_Skip_true in S1; subst c1.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ rewrite evaluate_Skip in He; injection He as <- <-.
exists (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
+ destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Ecmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
- (* c2 = Skip *)
apply is_Skip_true in S2; subst c2.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Encmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
+ rewrite evaluate_Skip in He; injection He as <- <-.
exists (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
- (* neither is Skip *)
pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
ci_split.
+ (* nr1 *) destruct b.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR1 eq_refl s); rewrite He in NR1; discriminate).
destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply (post_lines _ _ _ _ _ (append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+ (* nr2 *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR2 eq_refl s); rewrite He in NR2; discriminate).
destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply (post_lines _ _ _ _ _ (append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
+ (* general *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys)) + 1) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
destruct r as [r'|].
-- exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ apply (post_lines _ _ _ _ _ (append ys) (append ys ++ LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 ::
Label n m2 0 :: append xs ++ [Label n (m2 + 1) 0])); [discriminate|exact Hp].
++ cbn [pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn [fc_post halt_view OPTION_MAP] in Hp'.
destruct Hp' as (_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
cbn [pc upd_pc set_pc] in Hpc. cbn [labSem.code upd_pc set_pc] in Hpre.
match goal with
| Hj : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n (m2 + 1))) _ _ _),
Hl : loc_to_pc n (m2 + 1) _ = SOME ?E |- _ =>
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre)) as Hj';
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hl Hpre)) as Hl';
exists (1 + (ck + (1 + 0))), (upd_pc E t2)
end.
split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
set (JT := LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 :: Label n m2 0 ::
append xs ++ [Label n (m2 + 1) 0]).
eapply (post_jump_sub _ _ _ _ _ _ (append ys ++ JT)).
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ eapply (post_trans _ _ _ _ _ _ _ _ (append ys) JT (append ys ++ JT)); [exact Hp| |].
** eapply (post_jump_sub _ _ _ _ _ _ [] JT).
--- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply post_refl, state_rel_with_pc, Hs2.
--- rewrite Hpc. subst JT. len_tac.
** rewrite LENGTH_FILTER_app. reflexivity.
++ subst JT. cbn [pc upd_pc set_pc]. len_tac.
Qed.

Lemma flat_ShMemOp op r0 ad0 s : flat_price 0 (ShMemOp op r0 ad0, s).
Proof.
fc_intro. pose proof (evaluate_clock _ _ _ _ He) as spent. destruct ad0 as [ad w]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite word_exp_addr in He.
destruct (FLOOKUP (regs s) ad) as [[v|]|] eqn:Ead; try (injection He as <- <-; congruence).
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [lia|]. split; [intros _; lia|].
cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1; rewrite N.add_0_r; reflexivity.
+ split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
- apply N.eqb_neq in Ec0. pose proof (shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr) as Hok.
unfold shm_ok in Hok. destruct r as [x|].
+ destruct x; try contradiction. destruct Hok as [Hsh Hf].
exists 0, t1. split; [lia|]. split; [intros _; lia|]. cbn [fc_post halt_view]. split.
* rewrite N.add_0_r, lset_clock_same. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|lia|eassumption].
rewrite Hsh. reflexivity.
* rewrite Hf. sr_destruct Hs. exact Hffi.
+ destruct Hok as (f & l' & t' & Hsh & Hsr & Hpc & Hcd & Hck & R1 & R2 & R3 & R4 & R5).
exists 0, (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP]. post_split; try assumption.
* intros ck1. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|cbn; lia|eassumption].
rewrite share_mem_op_set_clock, Hsh. cbn beta iota. rewrite lset_io_clock.
cbn [io_fp_regs io_regs labSem.set_clock].
change (labSem.clock (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')))
with (labSem.clock t').
f_equal. f_equal. lia.
* cbn. rewrite Hcd. apply isPREFIX_REFL.
* split; [|exact Hsr]. cbn [pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.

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

(** The result counts added Lab ticks for the visited control path. A
    shared-memory operation spends the tick already present in Stack. *)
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

Theorem block_price_sound p budget : block_price p = Some budget ->
forall s : stackSem.state a c ffi_t, flat_price budget (p,s).
Proof.
revert budget. induction p; intros budget E start; cbn [block_price] in E; try discriminate E;
try (injection E as <-; first [apply flat_Skip|apply flat_Continue|apply flat_ShMemOp|apply flat_Halt|
apply flat_Inst|apply flat_Tick|apply flat_Return|apply flat_Raise|apply flat_Break|
apply flat_LocValue|apply flat_CodeBufferWrite|apply flat_FFI]).
all: destruct (block_price p1) as [m|] eqn:X; [|discriminate E];
destruct (block_price p2) as [b|] eqn:Y; [|discriminate E]; injection E as <-.
- apply flat_Seq; [apply IHp1; reflexivity|intros; apply IHp2; reflexivity].
- apply flat_If; [apply IHp1|apply IHp2]; reflexivity.
Qed.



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

















Lemma loosen_flat_witness b1 b2 res s2 t1 (L : list (line a)) n cs bs :
b1 <= b2 ->
(exists ck t2, ck <= b1 /\ (halt_view res <> None -> clock s2 <= labSem.clock t2) /\ fc_post res s2 t1 t2 ck L n cs bs) ->
exists ck t2, ck <= b2 /\ (halt_view res <> None -> clock s2 <= labSem.clock t2) /\ fc_post res s2 t1 t2 ck L n cs bs.
Proof. intros le (ck & t2 & B & P). exists ck,t2. split; [lia|exact P]. Qed.
Definition return_overhead (handler : option (prog a*(N*N))) normal exceptional :=
match handler with None => normal | Some _ => N.max (normal+1) exceptional end.









End FlatPricing.
End Qz1e0.

Module Qz1e1.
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
Import Qz1e0.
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
Definition flatten_rate {a} (ds:list (N*prog a)) :=
List.fold_right (fun f rest=>join_prices N.max (segment (snd f)) rest) (Some 0) ds.
Lemma flatten_lookup {a} (ds:list (N*prog a)) R : flatten_rate ds=Some R ->
forall i p,lookup i (fromAList ds)=Some p -> exists b,segment p=Some b /\ b<=R.
Proof.
intros checked i p E; rewrite sptree.lookup_fromAList in E; apply ALOOKUP_In in E.
induction ds as [|[n q] ds IH] in R,checked,E|-*; [contradiction|].
change (join_prices N.max (segment q) (flatten_rate ds)=Some R) in checked.
destruct (segment q) as [b|] eqn:B,(flatten_rate ds) as [d|] eqn:D; try discriminate checked.
injection checked as <-. destruct E as [eq|next]; [injection eq as _ <-; exists b; split; [exact B|lia]|].
destruct (IH d eq_refl next) as (e & P & bound); exists e; split; [exact P|lia].
Qed.
End Qz1e1.

Module Qz1e2.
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
Import Qz1e0 Qz1e1.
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
Lemma widen_price b d p s : b<=d -> flat_price b (p,s) -> flat_price d (p,s).
Proof.
intros B H; fc_intro. eapply loosen_flat_witness; [exact B|eapply H; eassumption].
Qed.
Lemma split_spent (R hi mid lo:N) : lo<=mid -> mid<=hi -> R*(hi-lo)=R*(hi-mid)+R*(mid-lo).
Proof. intros; rewrite <-N.mul_add_distr_l; f_equal; lia. Qed.
Lemma priced_seq R c1 c2 m b s : priced R m c1 s ->
(forall u, evaluate(c1,s)=(None,u) -> priced R b c2 u) -> priced R (m+b) (Seq c1 c2) s.
Proof.
intros first second. unfold priced,allowance in *. fc_intro. rewrite He; cbn [snd]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He.
destruct (evaluate (c1, s)) as [res1 s1] eqn:E1.
cbn [snd] in first. cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [flatten] in Hci.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (Hci1 : code_installed (pc t1) (append xs) (labSem.code t1) /\
code_installed (pc t1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH (FILTER (negb ∘ is_Label) (append (FST (if t then
(Append (Append xs (List [Label n 1 0])) ys, (nr1 || nr2, m2))
else (Append xs ys, (nr1 || nr2, m2)))))) =
LENGTH (FILTER (negb ∘ is_Label) (append xs)) + LENGTH (FILTER (negb ∘ is_Label) (append ys))).
{ destruct t; cbn [FST fst] in Hci |- *; rewrite ?append_Append, ?append_List in Hci |- *;
rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
apply code_installed_append_imp in Hci as [Hx Hy]; (split; [exact Hx|]);
[cbn [code_installed is_Label] in Hy; destruct Hy as [_ Hy]|];
(split; [exact Hy|]); rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|]; reflexivity. }
destruct Hci1 as (Hx & Hy & Hlen).
destruct res1 as [x|].
- injection He as <- <-.
destruct (first false (SOME x) s1 n l cs bs t1 E1 Hr Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (ck & t2 & B & remain & Hp).
exists ck, t2. split; [lia|]. split; [exact remain|]. cbn [fst snd] in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct (first false NONE s1 n l cs bs t1 E1 ltac:(discriminate) Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (ck & t2 & B & remain & Hp1).
cbn [fst snd] in Hp1. rewrite F1 in Hp1. cbn [FST fst] in Hp1. pose proof Hp1 as Hp1'.
cbn [fc_post halt_view OPTION_MAP] in Hp1'.
destruct Hp1' as (_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
assert (Hci2 : code_installed (pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact (code_installed_isPREFIX _ _ _ _ (conj Hy Hpre)). }
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) (cs ++ bs ++ [0])).
{ exact (every_is_some_loc_to_pc_prefix n _ _ _ (conj Hev Hpre)). }
rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
specialize (second s1 eq_refl). rewrite He in second; cbn [snd] in second.
pose proof (evaluate_clock _ _ _ _ E1); pose proof (evaluate_clock _ _ _ _ He).
rewrite (split_spent R (clock s) (clock s1) (clock s2)) by assumption.
destruct (second false r s2 n m1 cs bs t2 He Hr Hs1 Hca2 ltac:(cbn [fst snd]; rewrite F2; exact Hci2) Hev2)
as (ck' & t3 & B2 & remain2 & Hp2).
cbn [fst snd] in Hp2. rewrite F2 in Hp2. cbn [FST fst] in Hp2.
exists (ck + ck'), t3. split; [lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn [fst flatten]. rewrite F1, F2. exact Hlen.
Qed.
Lemma priced_if R cmp r1 ri c1 c2 left right s :
priced R left c1 s -> priced R right c2 s -> priced R (branch_cost c1 c2 left right) (If cmp r1 ri c1 c2) s.
Proof.
intros first second. unfold priced,allowance in *. fc_intro. rewrite He; cbn [snd].
set (d:=R*(clock s-clock s2)). set (m:=left+d). set (k:=right+d).
replace (branch_cost c1 c2 left right + d) with (branch_cost c1 c2 m k) by (unfold branch_cost,m,k;lia). unfold branch_cost.
pose proof (N.le_max_l m k). pose proof (N.le_max_r m k). rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var r1 s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm ri s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Eb; [|injection He as <- <-; congruence].
assert (Rx : read_reg r1 t1 = x) by (unfold get_var in Ex; exact (sr_regs _ _ _ _ Hs Ex)).
assert (Ry : reg_imm ri t1 = y) by exact (state_rel_get_var_imm _ _ _ _ (conj Hs Ey)).
assert (Ecmp : wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME b) by (rewrite Rx, Ry; exact Eb).
assert (Encmp : wordSem.word_cmp (negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME (negb b))
by (rewrite word_cmp_negate, Ecmp; reflexivity).
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [fst flatten] in Hci |- *.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (IH1 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append xs) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c1, s) = (r, s2) ->
exists ck t2, ck <= m /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append xs) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1. rewrite Hev1 in first; cbn [snd] in first; fold d m in first.
destruct (first false r s2 n l cs bs t1' Hev1 Hr Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca1)
ltac:(cbn [fst]; rewrite F1; exact Hc') Hv') as (ck & t2 & bound & remaining & Hp).
cbn [fst] in Hp. rewrite F1 in Hp. exists ck,t2; auto. }
assert (IH2 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append ys) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c2, s) = (r, s2) ->
exists ck t2, ck <= k /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append ys) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1. rewrite Hev1 in second; cbn [snd] in second; fold d k in second.
destruct (second false r s2 n m1 cs bs t1' Hev1 Hr Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca2)
ltac:(cbn [fst]; rewrite F2; exact Hc') Hv') as (ck & t2 & bound & remaining & Hp).
cbn [fst] in Hp. rewrite F2 in Hp. exists ck,t2; auto. }
clear first second.
destruct (is_Skip c1) eqn:S1, (is_Skip c2) eqn:S2; cbn [andb FST fst] in Hci |- *.
- (* both Skip *)
apply is_Skip_true in S1, S2; subst c1 c2.
destruct b; rewrite evaluate_Skip in He; injection He as <- <-.
all: exists 0, t1; split; [lia|]; split; [intros bad; contradiction bad; reflexivity|]; rewrite append_List; exact (post_refl _ _ _ _ _ Hs).
- (* c1 = Skip *)
apply is_Skip_true in S1; subst c1.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ rewrite evaluate_Skip in He; injection He as <- <-.
exists (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
+ destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Ecmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
- (* c2 = Skip *)
apply is_Skip_true in S2; subst c2.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Encmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
+ rewrite evaluate_Skip in He; injection He as <- <-.
exists (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
- (* neither is Skip *)
pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
ci_split.
+ (* nr1 *) destruct b.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR1 eq_refl s); rewrite He in NR1; discriminate).
destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply (post_lines _ _ _ _ _ (append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+ (* nr2 *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR2 eq_refl s); rewrite He in NR2; discriminate).
destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply (post_lines _ _ _ _ _ (append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
+ (* general *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys)) + 1) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (ck & t2 & bound & remaining & Hp).
destruct r as [r'|].
-- exists (1 + ck), t2. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ apply (post_lines _ _ _ _ _ (append ys) (append ys ++ LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 ::
Label n m2 0 :: append xs ++ [Label n (m2 + 1) 0])); [discriminate|exact Hp].
++ cbn [pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn [fc_post halt_view OPTION_MAP] in Hp'.
destruct Hp' as (_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
cbn [pc upd_pc set_pc] in Hpc. cbn [labSem.code upd_pc set_pc] in Hpre.
match goal with
| Hj : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n (m2 + 1))) _ _ _),
Hl : loc_to_pc n (m2 + 1) _ = SOME ?E |- _ =>
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre)) as Hj';
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hl Hpre)) as Hl';
exists (1 + (ck + (1 + 0))), (upd_pc E t2)
end.
split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
set (JT := LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 :: Label n m2 0 ::
append xs ++ [Label n (m2 + 1) 0]).
eapply (post_jump_sub _ _ _ _ _ _ (append ys ++ JT)).
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ eapply (post_trans _ _ _ _ _ _ _ _ (append ys) JT (append ys ++ JT)); [exact Hp| |].
** eapply (post_jump_sub _ _ _ _ _ _ [] JT).
--- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply post_refl, state_rel_with_pc, Hs2.
--- rewrite Hpc. subst JT. len_tac.
** rewrite LENGTH_FILTER_app. reflexivity.
++ subst JT. cbn [pc upd_pc set_pc]. len_tac.
Qed.


End AmortizedFlatten.
End Qz1e2.

Module Qz1e3.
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
Import Qz1e0 Qz1e1 Qz1e2.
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
Lemma priced_Call_none dest handler R s :
(forall body, find_code dest (regs s) (code s) = Some body -> clock s <> 0 -> priced R R body (dec_clock s)) -> priced R 0 (Call NONE dest handler) s.
Proof.
intros IH. unfold priced, allowance. fc_intro. rewrite He; cbn [snd]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct handler as [h|]; cbn [negb bool_decide decide option_eq_dec] in He.
{ replace (negb (bool_decide (SOME h = NONE))) with true in He
by (symmetry; apply Bool.negb_true_iff; destruct (bool_decide _) eqn:X; [apply bool_decide_spec in X; discriminate|reflexivity]).
injection He as <- <-; congruence. }
replace (negb (bool_decide (@NONE (prog a * (N * N)) = NONE))) with false in He
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1; rewrite N.add_0_r; reflexivity.
+ split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (call_jump s t1 dest (regs s) prog0 Hs ltac:(lia) (fun _ _ => eq_refl) Ef ltac:(eassumption))
as (loc & pc0 & El & Hl & Hstep).
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0' & Hcp0 & Hl0). rewrite Hl in Hl0. injection Hl0 as <-.

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
apply (priced_tail_post (R*(clock s-clock s')) _ _ t1 t1' 0 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] [])))
_ _ _ loc [] [] Eb); try reflexivity; try apply isPREFIX_REFL.
+ intros K. rewrite N.add_0_r. apply Hstep.
+ specialize (IH _ eq_refl Ec0). unfold priced, allowance in IH. rewrite Ep in IH. cbn [snd] in IH.
rewrite paid_call in IH by (first [eapply evaluate_clock; exact Ep | exact Ec0]).
exact (IH true res s' loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl; reflexivity)).
Qed.

Lemma priced_RawCall dest R s :
(forall prefix body, lookup dest (code s) = Some (Seq prefix body) -> clock s <> 0 -> priced R R body (dec_clock s)) -> priced R 0 (RawCall dest) s.
Proof.
intros IH. unfold priced, allowance. fc_intro. rewrite He; cbn [snd]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (lookup dest (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct prog0 as [| | | | | | p1 body | | | | | | | | | | | | | | | | | | | | | | | | | | | ];
cbn [dest_Seq] in He; try (injection He as <- <-; congruence).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1; rewrite N.add_0_r; reflexivity.
+ split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
- apply N.eqb_neq in Ec0.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).
cbn [call_args] in Hca0. apply Bool.andb_true_iff in Hca0 as [_ Hcab].
cbn [flatten] in Hcp0.
destruct (flatten false p1 dest (stack_alloc.next_lab (Seq p1 body) 2) [] []) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false body dest m1 [] []) as [ys [nr2 m2]] eqn:F2.
cbn [FST fst] in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite <- ?app_assoc in Hcp0. cbn [app] in Hcp0.
apply code_installed_append_imp in Hcp0 as [_ Hcp0]. cbn [code_installed is_Label] in Hcp0.
destruct Hcp0 as [Hl1 Hcy].

set (P1 := pc0 + LENGTH (FILTER (negb ∘ is_Label) (append xs))).
set (t1' := upd_pc P1 (labSem.dec_clock t1)).
apply (priced_tail_post (R*(clock s-clock s')) _ _ t1 t1' 0 _ (append ys) _ _ _ dest [] [] Eb); try reflexivity; try apply isPREFIX_REFL.
+ intros K. rewrite N.add_0_r. subst t1'.
apply (jump_taken0 _ dest 1 (n2w 0) [] 0); [lia|eassumption|exact Hl1].
+ specialize (IH _ _ eq_refl Ec0). unfold priced, allowance in IH. rewrite Ep in IH. cbn [snd] in IH.
rewrite paid_call in IH by (first [eapply evaluate_clock; exact Ep | exact Ec0]).
destruct (IH false res s' dest m1 [] [] t1' Ep Hr
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hcab
ltac:(cbn [fst]; rewrite F2; exact Hcy)
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)) as (ck & t2 & bound & remain & Hp).
cbn [fst] in Hp. rewrite F2 in Hp. exists ck,t2; auto.
Qed.

Lemma priced_JumpLower r1 r2 dest R s :
(forall body, lookup dest (code s) = Some body -> clock s <> 0 -> priced R R body (dec_clock s)) -> priced R 1 (JumpLower r1 r2 dest) s.
Proof.
intros IH. unfold priced, allowance. fc_intro. rewrite He; cbn [snd]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
destruct (FLOOKUP (regs s) r1) as [[x|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) r2) as [[y|]|] eqn:E2; try (injection He as <- <-; congruence).
pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
fl_norm Hci. ci_split.
destruct (asm.word_cmp Lower x y) eqn:Elw.
- cbn [find_code] in He. destruct (lookup dest (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0.
+ injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
* intros ck1; rewrite N.add_0_r; reflexivity.
* split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi.
+ apply N.eqb_neq in Ec0.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
enough (T : exists ck t2, ck <= 0+R*(clock s-clock s') /\ (halt_view res <> None -> clock s' <= labSem.clock t2) /\
fc_post res s' t1 t2 ck (append (FST (flatten t (JumpLower r1 r2 dest) n l cs bs))) n cs bs)
by (destruct T as (ck & t2 & bound & remain & post); exists ck,t2; split; [lia|auto]).
apply (priced_tail_post (R*(clock s-clock s')) _ _ t1 t1' 0 _ (append (FST (flatten true prog0 dest (stack_alloc.next_lab prog0 2) [] [])))
_ _ _ dest [] [] Eb); try reflexivity; try apply isPREFIX_REFL.
* intros K. rewrite N.add_0_r. subst t1'.
apply (jc_taken0 _ Lower r1 (Reg r2) dest 0 (n2w 0) [] 0); [lia|eassumption| |exact Hl0].
cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
* specialize (IH _ eq_refl Ec0). unfold priced, allowance in IH. rewrite Ep in IH. cbn [snd] in IH.
rewrite paid_call in IH by (first [eapply evaluate_clock; exact Ep | exact Ec0]).
exact (IH true res s' dest (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)).
- injection He as <- <-.
exists (1 + 0), (upd_pc (pc t1 + 1) t1). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|]. eapply post_jump_sub.
+ eapply jc_not_taken; [eassumption|]. cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
+ apply post_refl, state_rel_with_pc, Hs.
+ cbn. lia.
Qed.



End AmortizedFlatten.
End Qz1e3.

Module Qz1e4.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3.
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
- (* the loop continues *)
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
- (* the loop exits *)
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
End Qz1e4.

Module Qz1e5.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3.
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

Lemma priced_returning_call ret_handler lr l1 l2 dest handler R br bh s :
(forall p, find_code dest (regs s \\ lr) (code s) = Some p ->
clock s<>0 -> priced R R p (dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u, find_code dest (regs s \\ lr) (code s) = Some p ->
clock s<>0 -> evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (res,u) -> priced R br ret_handler u) ->
(forall h k1 k2, handler = Some (h,(k1,k2)) -> forall p res u, find_code dest (regs s \\ lr) (code s) = Some p ->
clock s<>0 -> evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (res,u) -> priced R bh h u) ->
priced R (1+return_overhead handler br bh) (Call (Some (ret_handler,(lr,(l1,l2)))) dest handler) s.
Proof.
intros callee normal exceptional. unfold priced, allowance in *. fc_intro. rewrite He; cbn [snd]. unfold return_overhead.
pose proof (N.le_max_l (br+1) bh) as normal_limit. pose proof (N.le_max_r (br+1) bh) as exceptional_limit. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca Hcah].
apply Bool.andb_true_iff in Hca as [Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn [fst flatten] in Hci |- *.
destruct (flatten false ret_handler n l cs bs) as [xs [nr1 m1]] eqn:F1.
assert (Hci_pre : True -> code_installed (pc t1)
([LabAsm (labLang.LocValue (link_reg t1) (Lab l1 l2)) (n2w 0) [] 0; compile_jump dest; Label l1 l2 0]
++ append xs) (labSem.code t1)).
{ intros _. destruct handler as [[p2 [k1 k2]]|].
- destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]]. cbn [FST fst] in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as [Hci _].
exact Hci.
- cbn [FST fst] in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof (Hci_pre Logic.I) as Hcp. cbn [app] in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct (clock s =? 0) eqn:Ec0.
{ injection He as <- <-. apply N.eqb_eq in Ec0. exists 0, t1. split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP result_view]. post_split; try reflexivity; try apply isPREFIX_REFL.
+ intros ck1; rewrite N.add_0_r; reflexivity.
+ split; [|lia]. sr_destruct Hs. lab_cbn. stk_fields. exact Hffi. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set (s' := set_var (link_reg t1) (Loc l1 l2) s).
set (ta := inc_pc (upd_reg (link_reg t1) (Loc l1 l2) t1)).
assert (Hsa : state_rel s' ta) by (apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs).
assert (Ef' : find_code dest (regs s') (code s') = SOME prog0).
{ destruct dest as [d|rr]; [exact Ef|]. cbn [find_code] in Ef |- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct (decide (link_reg t1 = rr)) as [E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn [regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct (decide (link_reg t1 = rr)); [contradiction|exact Ef]. }
match goal with Hl : loc_to_pc l1 l2 (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
destruct (call_jump s' ta dest (regs s') prog0 Hsa ltac:(subst ta; cbn; lia) (fun _ _ => eq_refl) Ef'
ltac:(subst ta; cbn [pc inc_pc set_pc upd_reg labSem.set_regs labSem.code]; eassumption))
as (loc & pc0 & El & Hl0 & Hstep).
assert (Hl0t : loc_to_pc loc 0 (labSem.code t1) = SOME pc0) by exact Hl0.
set (t1' := upd_pc pc0 (labSem.dec_clock ta)).
assert (Hpre_sim : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')).
{ intros K. rewrite (lev_locvalue _ (link_reg t1) l1 l2 (n2w 0) [] 0); [|cbn; lia|eassumption].
cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
replace (labSem.clock t1 + 1 + K - 1) with (labSem.clock ta + K) by (subst ta; cbn; lia).
exact (Hstep K). }
assert (Hs1' : state_rel (dec_clock s') t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hsa).
destruct (sr_code _ _ _ _ Hsa El) as (Hca0 & pc0' & Hcp0 & Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as <-.
destruct (evaluate (prog0, dec_clock s')) as [res sP] eqn:Ep.
pose proof (evaluate_clock _ _ _ _ Ep) as Cbody.
pose proof (paid_call R s' sP Cbody Ec0) as paid.
change (R+R*(clock (dec_clock s')-clock sP)=R*(clock s-clock sP)) in paid.
set (bm:=R*(clock s-clock sP)).
assert (spent_split : forall z : stackSem.state a c ffi_t, clock z<=clock sP -> R*(clock s-clock z)=bm+R*(clock sP-clock z)).
{ intros z Cz. apply split_spent; [exact Cz|]. change (clock sP<=clock s-1) in Cbody. lia. }
assert (HPa : res <> SOME Error -> exists ck t2, ck <= bm /\ (halt_view res <> None -> clock sP <= labSem.clock t2) /\ fc_post res sP t1' t2 ck
(append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) loc [] []).
{ intros Hre. specialize (callee _ eq_refl Ec0). fold s' in callee. rewrite Ep in callee. cbn [snd] in callee. rewrite paid in callee.
exact (callee true res sP loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hre Hs1'
ltac:(subst t1' ta; exact Hca0) ltac:(subst t1' ta; exact Hcp0)
ltac:(subst t1' ta; cbn; rewrite Hl0t; reflexivity)). }
pose proof (evaluate_clock prog0 (dec_clock s') res sP Ep) as HcP.
assert (T : len_reg t1' = len_reg t1 /\ ptr_reg t1' = ptr_reg t1 /\ len2_reg t1' = len2_reg t1 /\
ptr2_reg t1' = ptr2_reg t1 /\ link_reg t1' = link_reg t1 /\ labSem.code t1' = labSem.code t1)
by (subst t1' ta; repeat split).
destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
(* the facts about the handler part of the code *)
assert (Hhd : forall p2 k1 k2 ys nr2 m2, handler = SOME (p2, (k1, k2)) ->
flatten false p2 n m1 cs bs = (ys, (nr2, m2)) ->
asm_fetch_aux (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (labSem.code t1) =
SOME (LabAsm (Jump (Lab n m2)) (n2w 0) [] 0) /\
loc_to_pc k1 k2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1) /\
code_installed (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 -> F2. clear -HciAll F2. rewrite F2 in HciAll. cbn [FST fst] in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite <- ?app_assoc in HciAll. cbn [app] in HciAll.
ci_split. repeat split; assumption. }
change (evaluate (prog0, dec_clock (set_var (link_reg t1) (Loc l1 l2) s))) with (evaluate (prog0, dec_clock s')) in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as [x|]; [|injection He as <- <-; congruence].
destruct x as [w|w|k|k|w| |f|].
- (* Result *)
destruct (negb (bool_decide (w = Loc l1 l2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate)) as (ckP & tP & bp & remainP & HpP).
cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hll HpreP)) as HllP.
destruct (HwP _ HllP) as [HpcP HsP].
assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
{ intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
rewrite Hpre_sim, N.add_assoc. apply HevP. }
specialize (normal _ _ _ eq_refl Ec0 Ep). rewrite He in normal. cbn [snd] in normal.
rewrite spent_split by (eapply evaluate_clock; exact He).
destruct (normal false r s2 n l cs bs tP He Hr HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcar)
ltac:(cbn [fst]; rewrite F1; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (ckR & tR & boundR & remainR & HpR).
cbn [fst] in HpR. rewrite F1 in HpR. cbn [FST fst] in HpR.
destruct handler as [[p2 [k1 k2]]|].
+ destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
cbn [FST fst]. rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
set (TAIL := LabAsm (Jump (Lab n m2)) (n2w 0) [] 0 :: Label k1 k2 0 :: append ys ++ [Label n m2 0]).
destruct r as [r'|].
* exists ((1 + ckP) + ckR), tR. split; [lia|]. split; [exact remainR|].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- apply (post_lines _ _ _ _ _ (append xs)); [discriminate|exact HpR].
-- rewrite <- HpcP. subst TAIL. len_tac.
* pose proof HpR as HpR'. cbn [fc_post halt_view OPTION_MAP] in HpR'.
destruct HpR' as (_ & _ & _ & _ & _ & _ & HpreR & HpcR & HsR).
pose proof (isPREFIX_trans' _ _ _ HpreP HpreR) as Hpre1R.
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre1R)) as Hj'.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlm Hpre1R)) as Hlm'.
exists ((1 + ckP) + (ckR + (1 + 0))),
(upd_pc (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys))) tR). split; [lia|]. split; [intros bad; contradiction bad; reflexivity|].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- eapply (post_trans _ _ _ _ _ _ _ _ (append xs) TAIL (append xs ++ TAIL)); [exact HpR| |].
++ eapply (post_jump_sub _ _ _ _ _ _ [] TAIL).
** eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
** apply post_refl, state_rel_with_pc, HsR.
** rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++ rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite <- HpcP. len_tac.
+ exists ((1 + ckP) + ckR), tR. split; [lia|]. split; [exact remainR|]. cbn [FST fst]. rewrite ?append_Append, ?append_List. cbn [app].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs) _ _ _ HsimP HpR); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
- (* Exception *)
destruct handler as [[p2 [k1 k2]]|].
+ destruct (negb (bool_decide (w = Loc k1 k2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate)) as (ckP & tP & bp & remainP & HpP).
cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlk HpreP)) as HlkP.
destruct (HwP _ HlkP) as [HpcP HsP].
assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
{ intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
rewrite Hpre_sim, N.add_assoc. apply HevP. }
cbn [call_args] in Hcah.
specialize (exceptional p2 k1 k2 eq_refl _ _ _ eq_refl Ec0 Ep). rewrite He in exceptional. cbn [snd] in exceptional.
rewrite spent_split by (eapply evaluate_clock; exact He).
destruct (exceptional false r s2 n m1 cs bs tP He Hr HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcah)
ltac:(cbn [fst]; rewrite F2; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (ckH & tH & boundH & remainH & HpH).
cbn [fst] in HpH. rewrite F2 in HpH. cbn [FST fst] in HpH.
exists ((1 + ckP) + ckH), tH. split; [lia|]. split; [exact remainH|]. cbn [FST fst].
rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append ys) _ _ _ HsimP HpH); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
+ injection He as <- <-.
eapply loosen_flat_witness; [|apply (priced_tail_post bm _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [])]; [unfold bm;lia|reflexivity|exact Hpre_sim| | | | | | |];
try congruence; [rewrite T6; apply isPREFIX_REFL|exact (HPa ltac:(discriminate))].
- injection He as <- <-; congruence.
- injection He as <- <-; congruence.
- injection He as <- <-.
eapply loosen_flat_witness; [|apply (priced_tail_post bm _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [])]; [unfold bm;lia|reflexivity|exact Hpre_sim| | | | | | |];
try congruence; [rewrite T6; apply isPREFIX_REFL|exact (HPa ltac:(discriminate))].
- injection He as <- <-.
eapply loosen_flat_witness; [|apply (priced_tail_post bm _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [])]; [unfold bm;lia|reflexivity|exact Hpre_sim| | | | | | |];
try congruence; [rewrite T6; apply isPREFIX_REFL|exact (HPa ltac:(discriminate))].
- injection He as <- <-.
eapply loosen_flat_witness; [|apply (priced_tail_post bm _ _ t1 t1' 1 _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [])]; [unfold bm;lia|reflexivity|exact Hpre_sim| | | | | | |];
try congruence; [rewrite T6; apply isPREFIX_REFL|exact (HPa ltac:(discriminate))].
- injection He as <- <-; congruence.
Qed.
End AmortizedFlatten.
End Qz1e5.

Module Qz1e6.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Variable R:N.
Definition flatten_state s :=
(forall i p,lookup i (code s)=Some p -> exists b,segment p=Some b /\ b<=R) /\
(forall n,FST(SND(compile_oracle s n))=[]).
Lemma flatten_state_step p s r u : evaluate(p,s)=(r,u) -> flatten_state s -> flatten_state u.
Proof.
intros E [C O]. destruct (evaluate_code_bitmaps p s r u E) as (k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (C n q L)|].
apply in_map_iff in M as (x & <- & M); apply In_GENLIST_iff in M as (i & bound & ->).
cbn in L; rewrite O in L; discriminate.
- intro i; rewrite Eo; unfold shift_seq; apply O.
Qed.
Lemma found_price s (regs:fmap N (word_loc a)) (dest:(N+N)%type) p : flatten_state s -> find_code dest regs (code s)=Some p ->
exists b,segment p=Some b /\ b<=R.
Proof.
intros [C _]. destruct dest as [i|reg]; cbn [find_code]; [apply C|].
destruct (FLOOKUP regs reg) as [[|loc k]|]; try discriminate.
destruct (k=?0); [apply C|discriminate].
Qed.
Lemma join_checked f x y b : join_prices f x y=Some b ->
exists m n,x=Some m /\ y=Some n /\ b=f m n.
Proof. destruct x,y; cbn; intros H; try discriminate. injection H as <-; eauto. Qed.
Lemma widen_base b m p s : b<=m -> priced R b p s -> priced R m p s.
Proof. unfold priced,allowance; intros; eapply widen_price; [|eassumption];lia. Qed.
Theorem segment_sound : forall x:prog a*stackSem.state a c ffi_t,forall b,
segment (fst x)=Some b -> b<=R -> flatten_state (snd x) -> priced R b (fst x) (snd x).
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros b E bound T; cbn [fst snd] in *.
assert (short : forall q u d, clock u <= clock s -> (psize q < psize p)%nat ->
segment q=Some d -> d<=R -> flatten_state u -> priced R d q u).
{ intros q u d C S. apply (IH (q,u)). destruct (N.eq_dec (clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert (early : forall q u d, clock u < clock s ->
segment q=Some d -> d<=R -> flatten_state u -> priced R d q u).
{ intros q u d C. apply (IH (q,u));left;exact C. }
clear IH. destruct p; try solve [unfold priced; apply (widen_price b); [unfold allowance;apply N.le_add_r|apply block_price_sound; exact E]].
all: cbn [segment] in E.
- destruct o as [[q [lr [l1 l2]]]|].
+ apply join_checked in E as (br & bh & Br & Bh & ->). apply priced_returning_call.
* intros p L nz. destruct (found_price _ _ _ _ T L) as (d & D & le).
eapply widen_base; [exact le|]. eapply early; [cbn [set_var set_regs dec_clock set_clock clock];lia|exact D|exact le|exact T].
* intros p res u L nz Ev. eapply early; [pose proof (evaluate_clock _ _ _ _ Ev) as C;cbn [set_var set_regs dec_clock set_clock clock] in C;lia|exact Br|destruct o0 as [[h k]|];cbn [return_overhead] in bound;lia|].
eapply flatten_state_step;[exact Ev|exact T].
* intros h k1 k2 -> p res u L nz Ev. eapply early; [pose proof (evaluate_clock _ _ _ _ Ev) as C;cbn [set_var set_regs dec_clock set_clock clock] in C;lia|exact Bh|cbn [return_overhead] in bound;lia|].
eapply flatten_state_step;[exact Ev|exact T].
+ destruct o0; [discriminate|]. injection E as <-. apply priced_Call_none.
intros p L nz. destruct (found_price _ _ _ _ T L) as (d & D & le).
eapply widen_base;[exact le|]. eapply early;[cbn [dec_clock set_clock clock];lia|exact D|exact le|exact T].
- apply join_checked in E as (m & d & M & D & ->). apply priced_seq.
+ eapply short; [lia|cbn;lia|exact M|lia|exact T].
+ intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact D|lia|eapply flatten_state_step;eassumption].
- apply join_checked in E as (m & d & M & D & ->). apply priced_if;
eapply short; [lia|cbn;lia|exact M|unfold branch_cost in bound;lia|exact T|
lia|cbn;lia|exact D|unfold branch_cost in bound;lia|exact T].
- apply priced_loop; [exact bound|eapply short; [lia|cbn;lia|exact E|exact bound|exact T]|].
intros res u Ev cont nz. apply early; [pose proof (evaluate_clock _ _ _ _ Ev);cbn [dec_clock set_clock clock];lia|exact E|exact bound|].
change (flatten_state u); eapply flatten_state_step;eassumption.
- injection E as <-. apply priced_JumpLower. intros p L nz. destruct (proj1 T _ _ L) as (d & D & le).
eapply widen_base;[exact le|]. eapply early;[cbn [dec_clock set_clock clock];lia|exact D|exact le|exact T].
- injection E as <-. apply priced_RawCall. intros x y L nz.
destruct (proj1 T _ _ L) as (d & D & le). cbn [segment] in D.
apply join_checked in D as (i & j & I & J & ->). eapply widen_base;[|eapply early;[cbn [dec_clock set_clock clock];lia|exact J|lia|exact T]];lia.
Qed.
End AmortizedFlatten.
End Qz1e6.

Module Qz1e7.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).


Lemma flatten_entry R start s1 r s2 t1 out :
flatten_state R s1 -> evaluate(Call None (inl start) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc start 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state a c ffi_t,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ ticks <= (1+R)*clock s1+R /\ ticks-labSem.clock t2 <= (1+R)*(clock s1-clock s2)+R.
Proof.
intros table He Hs Hpc finish. assert (Hr:r<>Some Error) by (intros ->;destruct finish as [F|(n & F & _)]; discriminate).
pose proof He as He0.
rewrite evaluate_eqn in He. cbn [evaluate_body find_code] in He.
destruct (lookup start (code s1)) as [prog|] eqn:El; [|injection He as <- <-; congruence].
replace (negb (bool_decide (@NONE (stackLang.prog a * (N * N)) = NONE))) with false in He
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s1 =? 0) eqn:Ec0.
{ injection He as <- <-; destruct finish as [F|(n & F & _)];discriminate. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog, dec_clock s1)) as [res' s'] eqn:Ep.
destruct (bad_fun_return res') eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca & pc0 & Hci & Hl0). rewrite Hpc in Hl0. injection Hl0 as <-.
set (t1' := labSem.set_clock (labSem.clock t1 - 1) t1).
assert (Hs1 : state_rel (dec_clock s1) t1') by exact (state_rel_dec_clock _ _ Hs).
assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc start k (labSem.code t1'))) ([] ++ [] ++ [0]))
by (cbn [EVERY app]; change (labSem.code t1') with (labSem.code t1); rewrite Hpc; reflexivity).
destruct (proj1 table _ _ El) as (b & B & limit).
pose proof (segment_sound R (prog,dec_clock s1) b B limit table) as price.
unfold priced,allowance in price. cbn [fst snd] in price. rewrite Ep in price. cbn [snd] in price.
destruct (price true res' s' start (stack_alloc.next_lab prog 2) [] [] t1' Ep Hr Hs1 Hca Hci Hev1)
as (ck & t2 & bound & remain & Hp).
assert (Ht1' : forall K, labSem.set_clock (labSem.clock t1' + K) t1' = labSem.set_clock (labSem.clock t1 - 1 + K) t1) by reflexivity.
pose proof (evaluate_clock _ _ _ _ Ep) as C. change (clock s'<=clock s1-1) in C.
change (ck<=b+R*(clock s1-1-clock s')) in bound.
assert (pay : ck<=R*(clock s1-clock s')).
{ pose proof (paid_call R s1 s' C Ec0) as P. change (R+R*(clock s1-1-clock s')=R*(clock s1-clock s')) in P. lia. }
destruct finish as [halt|(n & -> & -> & Hh)].
{ unfold fc_post in Hp; rewrite halt in Hp. destruct Hp as [exec trace].
exists (labSem.clock t1-1+ck),t2. split; [rewrite <-Ht1';exact exec|].
split; [exact trace|]. specialize (remain ltac:(congruence)). split;nia. }
destruct Hp as (Hev & _ & _ & _ & _ & _ & Hpre & HA & HB).
destruct (evaluate_mono _ _ _ _ He0) as [_ Hsub].
assert (Hck : clock (set_clock (clock s' + 1) s') <> 0) by (cbn; lia).
destruct (Hh (set_clock (clock s' + 1) s') (conj Hsub Hck)) as (tt & Ett & Hfft & Ctt).
rewrite evaluate_eqn in Ett. cbn [evaluate_body find_code] in Ett.
cbn [code set_clock] in Ett.
destruct (lookup n (code s')) as [prog'|] eqn:El'; [|discriminate Ett].
replace (negb (bool_decide (@NONE (stackLang.prog a * (N * N)) = NONE))) with false in Ett
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
cbn [clock set_clock] in Ett.
replace (clock s' + 1 =? 0) with false in Ett by (symmetry; apply N.eqb_neq; lia).
rewrite fix_clock_evaluate in Ett.
change (dec_clock (set_clock (clock s' + 1) s')) with (set_clock (clock s' + 1 - 1) s') in Ett.
replace (clock s' + 1 - 1) with (clock s') in Ett by lia. rewrite sset_clock_same in Ett.
destruct (evaluate (prog', s')) as [r'' s''] eqn:Ep'.
destruct (bad_fun_return r'') eqn:Eb'; [discriminate Ett|]. injection Ett as -> ->.
assert (Hsome : IS_SOME (lookup n (code s'))) by (rewrite El'; reflexivity).
pose proof (HA n Hsome) as Hsome2.
destruct (loc_to_pc n 0 (labSem.code t2)) as [w2|] eqn:Ew2; [|discriminate Hsome2].
destruct (HB w2 eq_refl) as [-> Hs2].
destruct (sr_code _ _ _ _ Hs2 El') as (Hca' & pc0' & Hci' & Hl0'). rewrite Ew2 in Hl0'. injection Hl0' as <-.
assert (Hne0 : SOME (Halt (Word (n2w 0 : word a))) <> SOME Error) by discriminate.
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) ([] ++ [] ++ [0]))
by (cbn [EVERY app]; rewrite Ew2; reflexivity).
assert (tab' : flatten_state R s') by (eapply flatten_state_step;[exact Ep|exact table]).
destruct (proj1 tab' _ _ El') as (d & D & limit').
pose proof (segment_sound R (prog',s') d D limit' tab') as price'.
unfold priced,allowance in price'; cbn [fst snd] in price'; rewrite Ep' in price'; cbn [snd] in price'.
destruct (price' true _ tt n (stack_alloc.next_lab prog' 2) [] [] t2 Ep' Hne0 Hs2 Hca' Hci' Hev2)
as (ck' & t3 & bound' & remain' & Hp').
change (clock tt=clock s'+1-1) in Ctt.
assert (Q:clock s'-clock tt=0) by lia. rewrite Q,N.mul_0_r,N.add_0_r in bound'.
specialize (remain' ltac:(discriminate)). cbn [halt_view halt_word_view] in Hp'. destruct Hp' as [Ev' Hf'].
exists (labSem.clock t1-1+ck+ck'),t3.
split.
+ rewrite <- N.add_assoc, <-Ht1', N.add_assoc, Hev, Ev'.
replace (bool_decide ((n2w 0:word a)=n2w 0)) with true by (symmetry;apply bool_decide_spec;reflexivity). reflexivity.
+ split; [rewrite Hf';exact Hfft|split;nia].
Qed.
End AmortizedFlatten.
End Qz1e7.

Module Qz1e8.
Import Base.
Import Qz1e1.

Open Scope N_scope.
Example renamed_segment_maximum : flatten_rate StackNames.renamed=Some 7312.
Proof. vm_compute. reflexivity. Qed.
End Qz1e8.

Module Qz1e9.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Definition guest_labels_checked : labels_ok Sections.sections.
Proof. split; vm_compute; reflexivity. Qed.
Lemma guest_calling_convention :
EVERY (fun p => call_args p 10 11 12 13 1) (MAP SND StackNames.renamed).
Proof. vm_compute; reflexivity. Qed.
Lemma guest_entry_pc : loc_to_pc 0 0 Sections.sections = Some 0.
Proof. vm_compute; reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F) co save regs0 :
labSem.code s=Sections.sections ->
ptr_reg s=10 -> len_reg s=11 -> ptr2_reg s=12 -> len2_reg s=13 -> link_reg s=1 ->
~failed s -> (forall i, FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in (cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save -> io_regs s n i k=None) ->
(forall k n,k IN save -> cc_regs s n k=None) ->
(forall x,x IN mem_domain s -> w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s -> w2n x MOD 8=0) ->
state_rel (make_init (fromAList StackNames.renamed) co regs0 save s) s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H; rewrite lookup_fromAList in H. split.
+ rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map, Forall_forall in A. exact (A _ (ALOOKUP_In _ _ _ H)).
+ rewrite cod,<-Sections.sections_eq. apply code_installed_prog_to_section. split; [rewrite Sections.sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with |- _ /\ _ => split end;try assumption;try (rewrite link,len;discriminate); try (rewrite link,ptr;discriminate);
try (rewrite link,len2;discriminate);try (rewrite link,ptr2;discriminate).
+ intros i. destruct (co i) as [cfg [ps bs]] eqn:E. specialize (empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+ rewrite domain_fromAList,cod,<-Sections.sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+ rewrite cod;exact (proj1 (labels_ok_imp _ guest_labels_checked)).
+ unfold good_dimindex;vm_compute;auto.
Qed.
End Qz1e9.

Module Qz1ea.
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
End Qz1ea.

Module Qz1eb.
Import Base.
Import Qz1ea.

Open Scope N_scope.
Example reachable_removal_fragment : removable_table 6 StackAllocation.allocated=true.
Proof. vm_compute. reflexivity. Qed.
End Qz1eb.

Module Qz1ec.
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
End Qz1ec.

Module Qz1ed.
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
Import Qz1ec Qz1ea.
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
End Qz1ed.

Module Qz1ee.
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

Import Qz1ec Qz1ed Qz1ea.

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
- (* Result *)
destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
cbn [cc_post] in P2.
assert (Hlt2 : eval_lt (rh, s') (Call (SOME (rh, (lr, (l1, l2)))) dest h, s1)) by (left; cbn [snd]; lia).
destruct (IH (rh, s') Hlt2 r s2 t2 He Hr P2 Hrh ltac:(reached_body) ltac:(reached_table)) as (ck' & t3 & Zt3 & E3 & P3).
exists (ck + ck'), t3. split; [lia|]. split; [|exact P3].
call_prefix Ef'. replace (ck + ck' + clock t1 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite Pre, (add_clock_some _ _ _ ck ck' _ E2 ltac:(discriminate)). cbv beta iota.
rewrite Ex. cbn [negb]. rewrite N.add_comm. exact E3.
- (* Exception *)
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
End Qz1ee.

Module Qz1ef.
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
Import Qz1ea Qz1ee.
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
End Qz1ef.

Module Qz1f0.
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
End Qz1f0.

Module Qz1f1.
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
Import Qz1eb Qz1ef Qz1f0.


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
End Qz1f1.

Module Qz1f2.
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
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Section Entry.
Context {a : N} {B C Ffi : Type}.
Theorem priced_lab_entry : forall (mc_conf : machine_config a B C) (code : list (sec a))
(coracle : N -> config * list (sec a)) (c c' : config) (asm_conf : asm_config a) bytes (ms : B)
cbspace (t : asm_state a) m dm sdm i (ffi : ffi_state Ffi),
mc_conf_ok mc_conf /\
(no_share_mem_inst code ->
compiler_oracle_ok coracle c'.(labels) (LENGTH bytes) asm_conf mc_conf.(ffi_names)) /\
good_code (asmProps.config mc_conf.(target)) (@LN (spt N)) code /\
asm_conf = asmProps.config mc_conf.(target) /\
c.(labels) = LN /\ c.(pos) = 0 /\
lab_to_target.compile asm_conf c code = SOME (bytes, c') /\
c'.(lab_to_target.ffi_names) = SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm /\
MAP (fun rec => w2n (get_pc mc_conf.(target) ms) + entry_pc rec) c'.(shmem_extra) =
DROP i (MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =
ZIP (GENLIST (fun index => index + i) (LENGTH c'.(shmem_extra)),
MAP (fun rec => (nbytes rec, (Addr (addr_reg rec) (n2w (addr_off rec)),
(reg rec, (n2w (exit_pc rec) + get_pc mc_conf.(target) ms)%w)))) c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) = SOME i /\
cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword a /\
(forall ffis, c.(lab_to_target.ffi_names) = SOME ffis ->
EVERY (fun x => ⌜exists s, x = ExtCall s⌝) ffis) ->
exists layout labs,
remove_labels (init_clock c) asm_conf 0 LN (TAKE i mc_conf.(ffi_names)) (filter_skip code)
= Some (layout,labs) /\
let s := make_init mc_conf ffi t m dm sdm ms (filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target) ms + n2w (LENGTH bytes))%w cbspace
((fun '(c0,cs) => (c0, filter_skip cs)) ∘ coracle) in
state_rel (mc_conf,(layout,(labs,get_pc mc_conf.(target) ms))) s t ms /\
oracle_tie mc_conf ms s.
Proof.
intros mc_conf code coracle c c' asm_conf bytes ms cbspace t m dm sdm i ffi
(Hmc & Horc & Hgood & -> & Hlab & Hpos & Hcomp & Hffi & Hgis & Hmap & Hmmio_info & Hnios
& Hmmio & Hbound & Hffis).
set (cfg := asmProps.config mc_conf.(target)) in *.
set (pc0 := get_pc mc_conf.(target) ms) in *.
unfold lab_to_target.compile in Hcomp.
destruct (sc_compile_lab_inv _ _ _ _ _ Hcomp)
as (ffis & code2 & labs & nf & sh & Hsub & Hsome & Hnone & Hrl & Hg & -> & Elabs & Effi & Esh).
rewrite Hlab, Hpos in Hrl. rewrite Hpos in Hg.
rewrite Elabs in Horc. rewrite Esh in Hmap, Hmmio_info.
rewrite Effi in Hffi. injection Hffi as Efn.
(* the ffi names given to the compiler are all [ExtCall]s *)
assert (Hext : EVERY (fun x => ⌜exists s, x = ExtCall s⌝) ffis).
{ destruct (lab_to_target.ffi_names c) as [f|] eqn:Ecf.
- rewrite <- (Hsome f eq_refl). exact (Hffis f eq_refl).
- rewrite (Hnone eq_refl). exact (find_ffi_names_EVERY _ _ eq_refl). }
destruct (get_shmem_info_MappedRead_or_MappedWrite _ _ _ _ _ _ Hg) as (l & El & Hl).
cbn [app] in El. subst l.
assert (Hi : mmio_pcs_min_index mc_conf.(ffi_names) = SOME (LENGTH ffis)).
{ rewrite <- Efn. apply mmio_pcs_min_index_APPEND_thm. split; [|exact Hext].
unfold is_true in *. rewrite EVERY_Forall, List.Forall_forall in *. intros x Hx.
apply bool_decide_spec. apply Sh_not_Ext. exact (proj1 (bool_decide_spec _) (Hl x Hx)). }
rewrite Hmmio in Hi. injection Hi as ->.
pose proof Hmc as (Mg & Menc & _).
pose proof Hgis as (_ & _ & I3 & I4 & _). rewrite I3 in I4.
pose proof I4 as (_ & _ & _ & _ & _ & _ & _ & i' & Si & S8 & _ & _).
rewrite Hmmio in Si. injection Si as <-.
exists code2,labs. split.
- rewrite <- Efn,sc_TAKE_LENGTH_APPEND. exact Hrl.
- cbv zeta. split; [|apply oracle_tie_make_init].
apply (IMP_state_rel_make_init mc_conf (filter_skip code) code2 _ labs (LENGTH ffis) (init_clock c) ms
cbspace t m dm sdm nf sh
(MAP (fun rec => {| entry_pc := w2n pc0 + entry_pc rec; nbytes := nbytes rec;
addr_reg := addr_reg rec; addr_off := addr_off rec; reg := reg rec;
exit_pc := w2n pc0 + exit_pc rec |}) sh) ffi).
split; [exact (sc_good_code_filter_skip _ _ _ Hgood)|].
split; [exact Hmc|].
split.
{ intros Hns. apply (proj1 (no_share_mem_filter_skip code)) in Hns. destruct (Horc Hns) as [O1 O2]. split.
- intros k. specialize (O1 k). cbv beta. destruct (coracle k) as [cf cd].
destruct O1 as [Og On]. split; [exact (sc_good_code_filter_skip _ _ _ Og)|].
apply (proj2 (no_share_mem_filter_skip cd)), On.
- cbv beta. destruct (coracle 0) as [cf cd]. exact O2. }
split.
{ rewrite <- Efn, sc_TAKE_LENGTH_APPEND, find_ffi_names_filter_skip.
rewrite (FILTER_EVERY_id _ _ (find_ffi_names_EVERY code _ eq_refl)).
rewrite <- find_ffi_names_filter_skip. exact Hsub. }
split; [rewrite <- Efn, sc_TAKE_LENGTH_APPEND; exact Hrl|].
split; [exact Hgis|].
split; [exact Hg|].
split; [reflexivity|].
split; [rewrite <- Efn; apply sc_DROP_LENGTH_APPEND|].
split; [exact Hmmio|].
split; [rewrite map_map; exact Hmap|].
split.
{ rewrite Hmmio_info, LENGTH_MAP', map_map. f_equal. f_equal. apply map_ext. intros rec.
cbn [nbytes addr_reg addr_off reg exit_pc]. f_equal. f_equal. f_equal.
unfold pc0. rewrite <- word_add_n2w, n2w_w2n. apply WORD_ADD_COMM. }
split; [apply no_install_or_no_share_mem_filter_skip, Hnios|].
(* the code buffer does not overlap the ffi entry points *)
intros bn Hbn Hm. apply MEM_TAKE_EL in Hm as (k & Hk & _ & Hel).
destruct (S8 k Hk) as (_ & _ & _ & _ & Hf).
pose proof (find_index_EL _ _ _ _ Hf) as Hel'.
rewrite N.sub_0_r, Hel in Hel'.
set (X := (3 + k) * ffi_offset) in *.
set (L := LENGTH (prog_to_bytes code2)) in *.
assert (Hz : (n2w (bn + L + X) : word a) = n2w 0).
{ rewrite <- !word_add_n2w. unfold pc0 in *.
transitivity ((n2w bn + n2w L + get_pc mc_conf.(target) ms) - get_pc mc_conf.(target) ms + n2w X)%w;
[word_ring|]. rewrite Hel'. word_ring. }
apply (f_equal w2n) in Hz. rewrite !w2n_n2w in Hz.
assert (Hlt : bn + L + X < dimword a) by (unfold X, ffi_offset in *; lia).
rewrite N.mod_small in Hz by exact Hlt. rewrite N.mod_small in Hz by lia.
unfold X, ffi_offset in Hz. lia.
Qed.
End Entry.
End Qz1f2.

Module Qz1f3.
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

Section Filtering.
Context {a:N} {c F:Type}.
Lemma filter_at_clock (filtered original:labSem.state a c F) fuel :
lab_filterProof.state_rel filtered original ->
lab_filterProof.state_rel (labSem.set_clock fuel filtered) (labSem.set_clock fuel original).
Proof.
intros [(cc & -> & comp) ok]. split;[exists cc;split;[reflexivity|exact comp]|exact ok].
Qed.
Theorem filtered_halt_within (filtered original:labSem.state a c F) fuel out u :
lab_filterProof.state_rel filtered original ->
labSem.evaluate (labSem.set_clock fuel original)=(targetSem.Halt out,u) ->
exists v,labSem.evaluate(labSem.set_clock fuel filtered)=(targetSem.Halt out,v) /\ labSem.ffi v=labSem.ffi u.
Proof.
intros R run. destruct (labSem.evaluate(labSem.set_clock fuel filtered)) as [answer v] eqn:E.
pose proof (filter_at_clock _ _ fuel R) as positioned.
destruct (lab_filterProof.filter_correct _ _ _ _ (conj E (conj positioned (proj2 positioned))))
as (extra & w & replay & trace).
assert (nt:targetSem.Halt out<>targetSem.TimeOut) by discriminate.
pose proof (labProps.evaluate_ADD_clock (labSem.set_clock fuel original) (targetSem.Halt out) u extra (conj run nt)) as grown.
change (labSem.evaluate(labSem.set_clock (fuel+extra) original)=(answer,w)) in replay.
change (labSem.evaluate(labSem.set_clock (fuel+extra) original)=(targetSem.Halt out,labSem.set_clock (labSem.clock u+extra) u)) in grown.
rewrite grown in replay. injection replay as <- <-. exists v;split;[reflexivity|exact trace].
Qed.
End Filtering.
End Qz1f3.

Module Qz1f4.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Definition guest_stack := snd(snd(snd Stack.stackResult)).
Lemma guest_stack_sections :
stack_to_lab.compile (backend.stack_conf baselineBackendConfig) (backend.data_conf baselineBackendConfig)
guest_heap_limit guest_frame_reg (asm.addr_offset ac) guest_stack=Sections.sections.
Proof.
unfold stack_to_lab.compile,guest_stack,guest_heap_limit,guest_frame_reg.
rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq,StackRemoval.removed_eq,StackNames.renamed_eq. apply Sections.sections_eq.
Qed.
Lemma guest_encoder_pre : labProps.all_enc_ok_pre ac Sections.sections.
Proof.
rewrite <-guest_stack_sections.
apply (pan_to_targetProof.pan_to_lab_all_enc_ok_pre (machineConfig baselineSubmission) baselineBackendConfig
sourceDeclarations WordPipeline.optimized [] (fst Stack.stackResult) (fst(snd Stack.stackResult)) (fst(snd(snd Stack.stackResult))) guest_stack).
split;[change (word_to_word.compile (backend.word_to_word_conf baselineBackendConfig) ac (pan_to_word.compile_prog (asm.ISA ac) sourceDeclarations)=([],WordPipeline.optimized));unfold ac;rewrite Frontend.frontend_eq;exact WordPipeline.word_pipeline_eq|].
split;[exact Stack.stackResult_eq|]. split;[exact source_good_panops|]. split;[exact baseline_backend_configuration|].
split;[rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|discriminate].
Qed.
Lemma guest_native_code_good : basic.good_code ac (LN:spt(spt N)) Sections.sections.
Proof.
eapply (pan_to_lab_good_code_lemma baselineBackendConfig _ _ _ guest_stack Sections.sections ac ac
(fst Stack.stackResult) (fst(snd Stack.stackResult)) (fst(snd(snd Stack.stackResult))) WordPipeline.optimized
(backend.word_to_word_conf baselineBackendConfig) Frontend.words [] sourceDeclarations).
split;[exact guest_stack_sections|]. split;[exact Stack.stackResult_eq|]. split;[exact WordPipeline.word_pipeline_eq|].
split;[exact Frontend.frontend_eq|]. exact (conj guest_labels_checked guest_encoder_pre).
Qed.
Lemma guest_no_install : labProps.no_install Sections.sections.
Proof.
rewrite <-guest_stack_sections. eapply (from_pan_to_lab_no_install ac (backend.word_to_word_conf baselineBackendConfig)
sourceDeclarations (asm.ISA ac) Frontend.words [] WordPipeline.optimized (fst Stack.stackResult)
(fst(snd Stack.stackResult)) (fst(snd(snd Stack.stackResult))) guest_stack).
split; [exact source_distinct_names|]. split; [discriminate|]. split;[exact Frontend.frontend_eq|].
split;[exact WordPipeline.word_pipeline_eq|exact Stack.stackResult_eq].
Qed.
End Qz1f4.

Module Qz1f5.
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
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Import Qz1f2 Qz1f3.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qzf6.
Local Opaque Target.targetResult nativeCode bitmaps baselineBackendConfig.
Definition guest_target_config := match Target.targetResult with Some (_,cfg)=>cfg|None=>baseline_lab_config end.
Lemma target_config_binding : Target.targetResult=Some(nativeCode,guest_target_config) /\
lab_to_target.ffi_names guest_target_config=Some baselineNames /\ lab_to_target.shmem_extra guest_target_config=baselineMmio.
Proof.
destruct ConcreteCertificate.concrete_compilation as (cfg & compiled & names & shared).
rewrite Complete.staged_compilation_eq in compiled. unfold Complete.result in compiled. unfold guest_target_config.
destruct Target.targetResult as [[bytes target]|]; [|discriminate compiled].
pose proof (f_equal (fun z=>match fst z with Some (b,_)=>b|None=>[] end) compiled) as B.
change (bytes=nativeCode) in B. subst bytes.
pose proof (f_equal (fun z=>match fst z with Some (_,(_,k))=>backend.lab_conf k|None=>baseline_lab_config end) compiled) as C.
change (target=backend.lab_conf cfg) in C. split;[reflexivity|]. rewrite C;exact (conj names shared).
Qed.
Lemma guest_lab_compilation : lab_to_target.compile ac baseline_lab_config Sections.sections=Some(nativeCode,guest_target_config).
Proof. unfold baseline_lab_config; rewrite Target.targetResult_eq;exact (proj1 target_config_binding). Qed.
End Qz1f5.

Module Qz1f6.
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
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Import Qz1f2 Qz1f3.
Section Entry.
Context {a : N} {B C Ffi : Type}.
Theorem priced_aligned_entry : forall (mc_conf : machine_config a B C) (code : list (sec a))
(coracle : N -> config * list (sec a)) (c c' : config) (asm_conf : asm_config a) bytes (ms : B)
cbspace (t : asm_state a) m dm sdm i (ffi : ffi_state Ffi),
mc_conf_ok mc_conf /\
(no_share_mem_inst code ->
compiler_oracle_ok coracle c'.(labels) (LENGTH bytes) asm_conf mc_conf.(ffi_names)) /\
good_code (asmProps.config mc_conf.(target)) (@LN (spt N)) code /\
asm_conf = asmProps.config mc_conf.(target) /\
c.(labels) = LN /\ c.(pos) = 0 /\
lab_to_target.compile asm_conf c code = SOME (bytes, c') /\
c'.(lab_to_target.ffi_names) = SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm /\
MAP (fun rec => w2n (get_pc mc_conf.(target) ms) + entry_pc rec) c'.(shmem_extra) =
DROP i (MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =
ZIP (GENLIST (fun index => index + i) (LENGTH c'.(shmem_extra)),
MAP (fun rec => (nbytes rec, (Addr (addr_reg rec) (n2w (addr_off rec)),
(reg rec, (n2w (exit_pc rec) + get_pc mc_conf.(target) ms)%w)))) c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) = SOME i /\
cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword a /\
(forall ffis, c.(lab_to_target.ffi_names) = SOME ffis ->
EVERY (fun x => ⌜exists s, x = ExtCall s⌝) ffis) ->
forall ticks out u,
let original := make_init mc_conf ffi t m dm sdm ms code (lab_to_target.compile asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace coracle in
labSem.evaluate (labSem.set_clock ticks (align_dm (align_sdm original)))=(Halt out,u) ->
exists layout labs,
remove_labels (init_clock c) asm_conf 0 LN (TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered := make_init mc_conf ffi t m dm sdm ms (filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace ((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle) in
state_rel (mc_conf,(layout,(labs,get_pc mc_conf.(target) ms))) filtered t ms /\ oracle_tie mc_conf ms filtered /\
exists v,labSem.evaluate (labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u.
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre ticks out u orig run.
destruct (priced_lab_entry mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)
as (layout & labs & check & machine & tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof (proj1 (proj1 pre)) as dim.
change (labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u)) in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct (labSem.evaluate (labSem.set_clock ticks orig)) as [r v] eqn:E.
injection run as -> <-.
change (labSem.ffi (align_dm (align_sdm v))) with (labSem.ffi v). eapply filtered_halt_within; [|exact E].
split;[exists (compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro; try reflexivity. cbn [orig make_init labSem.pc]. rewrite lab_filterProof.adjust_pc_0; reflexivity.
Qed.

End Entry.
End Qz1f6.

Module Qz1f7.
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
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

(** The compiler's installed-state witness carries the same layout that
    deterministic label resolution produces on the filtered sections. *)
Import Qz1f2 Qz1f3.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qzf6.
Import Configuration ReducedTypes.
Import Challenge NatE Parameters SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import Qz1f4 Qz1f5 Qzf8 Qz1f6 Qze9.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Definition guest_lab_start input ms :=
align_dm (align_sdm (make_init (machineConfig baselineSubmission) (sourceFfi input) bootstrapEndpoint
(packedWordMemory installedMemory) baselineDataDomain submissionSharedDomain ms Sections.sections (lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w (LENGTH nativeCode))%w 3788 (fun _=>(guest_target_config,[])))).
Theorem finite_from_aligned_entry limit :
Certificate baselineSubmission infinity ->
(forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->
exists ticks u,labSem.evaluate(labSem.set_clock ticks (guest_lab_start input ms))=(Halt out,u) /\ ticks<=limit) ->
Certificate (with_budget baselineSubmission (guest_native_budget limit)) (finite (guest_native_budget limit)).
Proof.
intros baseline runs. apply finite_of_guest_lab_consumption;[exact baseline|].
intros input gas out events source covered ms R. destruct (runs input gas out events source covered ms R) as (ticks & u & run & bound).
set (mc:=machineConfig baselineSubmission).
pose proof (baseline_pan_installed ms R) as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as (ast & mem & ptr & dm & sdm & Hp & Hgis & Hshared & A2 & A4 & Ab & le & room & disj & B0 & B1 & B2 & B3 & B4 & bits & names & meta).
destruct (meta baselineFirst baseline_mmio_min_index) as (map_ok & mmio & size).
destruct target_config_binding as (_ & F & Sh).
assert (pos:lab_to_target.pos guest_target_config=LENGTH nativeCode).
{ pose proof (backendProof.compile_lab_LENGTH ac baseline_lab_config (filter_skip Sections.sections) nativeCode guest_target_config guest_lab_compilation) as P.
change (lab_to_target.pos baseline_lab_config) with 0 in P. rewrite N.add_0_r in P;exact P. }
assert (oracle:init_defs.compiler_oracle_ok (fun _=>(guest_target_config,[])) (labels guest_target_config) (LENGTH nativeCode) ac (targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact (conj eq_refl (conj pos F)). }
destruct (priced_aligned_entry mc Sections.sections (fun _=>(guest_target_config,[]))
baseline_lab_config guest_target_config ac nativeCode ms 3788 bootstrapEndpoint (packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst (sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact guest_native_code_good|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact guest_lab_compilation|];split;[exact F|];
split;[exact (baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact guest_no_install|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
ticks out u run) as (layout & labs & check & machine & tie & v & halt & trace).
match type of machine with state_rel (_,(_,(_,?pc))) ?s ?a _ => exists s,layout,labs,pc,a,out,v,ticks end.
split;[exact check|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact machine|]. split;[exact tie|].
split;[exact halt|lia].
Qed.
End Qz1f7.

Module Qz1f8.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Definition stack_oracle (_:N) : lab_to_target.config * (list(N*prog 64)*list(word 64)) := (guest_target_config,([],[])).
Definition guest_saved := set(targetSem.callee_saved_regs (machineConfig baselineSubmission)).
Definition named_start input ms :=
stack_to_labProof.make_init (fromAList StackNames.renamed) stack_oracle (MAP (stack_names.find_name guest_names) [2;3;4]) guest_saved (guest_lab_start input ms).
Lemma named_start_related input ms : stack_to_labProof.state_rel (named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed; try reflexivity;try discriminate.
- change (~(1 IN guest_saved)). unfold guest_saved;rewrite <-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact (@backendProof.byte_aligned_MOD 64 (or_intror eq_refl) x (proj2 H)).
- intros x H. exact (@backendProof.byte_aligned_MOD 64 (or_intror eq_refl) x (proj2 H)).
Qed.
Lemma named_entry_location input ms : loc_to_pc 0 0 (labSem.code (guest_lab_start input ms))=Some(pc (guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
Lemma checked_guest_stack : stack_to_labProof.good_code guest_frame_reg Qz1f4.guest_stack.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) stack_oracle (named_start input ms).
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle StackAllocation.allocated (removed_start input ms).
Proof.
pose proof (stack_to_labProof.initialization_discharge guest_names (backend.data_conf baselineBackendConfig) false (asm.addr_offset ac)
guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location Qz1f4.guest_stack stack_oracle
(fromAList StackNames.renamed) stack_oracle guest_saved (guest_lab_start input ms) checked_guest_stack) as D.
assert (saved : EVERY (fun r=>@bool_decide (stack_names.find_name guest_names (r+guest_frame_reg-2) IN guest_saved) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as [<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize (D ltac:(intros;repeat split;reflexivity) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) riscv_names_bijective saved).
unfold Qz1f4.guest_stack in D. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq in D.
unfold removed_start,named_start. rewrite <-StackRemoval.removed_eq. exact D.
Qed.
End Qz1f8.

Module Qz1f9.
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
Import Qz1e0 Qz1e1 Qz1e2 Qz1e3 Qz1e4 Qz1e5 Qz1e6.
Import Qz1e7 Qz1e8.


Import Qz1e9 Qz1f1.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz1f7 Qz1f5 Qz1f4.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory HeaderInstallation BitmapSeparation InstallationDomains PanInstallation ArtifactFacts.
Import Parameters BaselineArtifactLayout.
Import Configuration.
Import asmProps.
Import targetSem.
Import stack_removeProof.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic.

Local Opaque nativeCode bitmaps installedMemory packedWordMemory bootstrapEndpoint.
Lemma rearrange {A} (h b p:A->Prop) :
((p INTER b) UNION (h INTER p)) = ((h UNION b) INTER p).
Proof. apply set_ext; intros x; unfold pred_set.INTER,pred_set.UNION,pred_set.IN;tauto. Qed.
Lemma rearrange_disjoint {A} (h b p:A->Prop) : DISJOINT h b -> DISJOINT (p INTER b) (h INTER p).
Proof. rewrite !DISJOINT_iff;intros D x;specialize (D x);unfold pred_set.INTER,pred_set.IN;tauto. Qed.
Lemma guest_heap_part :
word_list_exists (n2w sourceBase) (w2n (n2w ramEnd-n2w sourceBase:word 64)%w DIV 8)
(fun2set (packedWordMemory installedMemory,baselineHeapStackDomain INTER (fun w=>byte_aligned w))).
Proof.
replace (baselineHeapStackDomain INTER (fun w=>byte_aligned w)) with (fun x:word 64=>word_ls (n2w sourceBase) x /\ word_lo x (n2w ramEnd) /\ byte_aligned x).
2:{ rewrite <-numeric_heap_stack_domain;apply set_ext;intros x;unfold pred_set.INTER,pred_set.IN;tauto. }
rewrite (pan_to_targetProof.aligned_interval_addresses (n2w sourceBase:word 64) (n2w ramEnd) (or_intror eq_refl))
by (vm_compute;reflexivity || discriminate).
apply backendProof.word_list_exists_imp; split;[reflexivity|]. split;[vm_compute;reflexivity || discriminate|right;reflexivity].
Qed.
Theorem guest_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.memory_assumption guest_names bitmaps 0 (guest_lab_start input ms).
Proof.
intros R. destruct bootstrap_endpoint_heap_registers as (_ & H11 & H12 & H13).
destruct R as (_ & Hpc & _). rewrite bootstrap_endpoint_pc in Hpc.
exists (n2w sourceBase),(n2w stackStart),(n2w ramEnd),(n2w (initDataRam+24)).
split;[change (Word (asmSem.regs bootstrapEndpoint 11)=Word(n2w sourceBase));rewrite H11;reflexivity|].
split;[change (Word (asmSem.regs bootstrapEndpoint 12)=Word(n2w stackStart));rewrite H12;reflexivity|].
split;[change (Word (asmSem.regs bootstrapEndpoint 13)=Word(n2w ramEnd));rewrite H13;reflexivity|].
change (labSem.mem (guest_lab_start input ms)) with (packedWordMemory installedMemory).
split;[exact (installed_source_header_word 0 ltac:(lia))|].
split;[rewrite baseline_bitmap_end_address;exact (installed_source_header_word 1 ltac:(lia))|].
split;[rewrite (proj1 (proj2 original_literal_sizes));exact (installed_source_header_word 2 ltac:(lia))|].
change (wordSem.position (labSem.code_buffer (guest_lab_start input ms))) with (get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w.
change (wordSem.space_left (labSem.code_buffer (guest_lab_start input ms))) with 3788.
rewrite Hpc,(proj1 original_literal_sizes).
split;[exact (installed_source_header_word 3 ltac:(lia))|].
split;[exact (installed_source_header_word 4 ltac:(lia))|].
split;[reflexivity|]. do 5 (split;[vm_compute;reflexivity|]).
change (labSem.mem_domain (guest_lab_start input ms)) with (baselineDataDomain INTER (fun w=>byte_aligned w)).
replace (baselineDataDomain INTER (fun w=>byte_aligned w)) with
(((fun w:word 64=>byte_aligned w) INTER baselineBitmapByteDomain) UNION (baselineHeapStackDomain INTER (fun w=>byte_aligned w))).
2: { exact (rearrange baselineHeapStackDomain baselineBitmapByteDomain byte_aligned). }
apply pan_to_targetProof.STAR_same_memory;[apply baseline_bitmap_installed_separation|exact guest_heap_part|].
apply rearrange_disjoint,baseline_bitmap_heap_stack_disjoint.
Qed.
Import Qz1f8.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact (guest_memory_setup input ms R)].
Qed.
End Qz1f9.

Module Qz1fa.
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

(** For the straight-line code produced by expression lowering, a successful
    comparison's live-variable cut consumes exactly one Loop clock tick. *)
Fixpoint normal_delta {a} (p : loopLang.prog a) : option N :=
match p with
| Skip | Assign _ _ | Load32 _ _ | LoadByte _ _ | Arith _ | Primitive _ _ _ | SetGlobal _ _ => Some 0
| Tick => Some 1
| Seq x y => match normal_delta x,normal_delta y with Some m,Some n=>Some (m+n) | _,_=>None end
| If _ _ _ x y _ => match normal_delta x,normal_delta y with Some m,Some n =>
if m=?n then Some (1+m) else None | _,_=>None end
| Mark q => normal_delta q
| _ => None end.
Lemma normal_cut {a F} live r (s t : state a F) : cut_res live (r,s)=(None,t) ->
r=None /\ clock s=1+clock t.
Proof.
destruct r; [discriminate|]. cbn [cut_res IS_SOME]. destruct (cut_state live s) as [u|] eqn:C; [|discriminate].
destruct (clock u=?0) eqn:Z; [discriminate|]. apply N.eqb_neq in Z; intros [= <-]; split; [reflexivity|].
apply cut_state_clock in C; cbn [dec_clock set_clock clock]; lia.
Qed.
Theorem normal_delta_exact {a F} (p : loopLang.prog a) n : normal_delta p=Some n ->
forall s t : state a F, evaluate (p,s)=(None,t) -> clock s=n+clock t.
Proof.
revert n; induction p; try rename n into name; intros n H st t E; cbn [normal_delta] in H; try discriminate H.
all: try match type of H with Some _ = Some _ => injection H as <- end.
all: rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
all: try solve [repeat match type of E with context [match ?x with _ => _ end] => destruct x eqn:? end;
try discriminate E; injection E as <-; reflexivity].
- destruct (loop_arith _ _) as [u|] eqn:A; [|discriminate E]. injection E as <-; symmetry; exact (loop_arith_clock _ _ _ A).
- destruct (normal_delta p1) as [x|] eqn:X, (normal_delta p2) as [y|] eqn:Y; try discriminate H.
injection H as <-. rewrite fcl_evaluate in E. destruct (evaluate (p1,st)) as [[o|] u] eqn:A; [discriminate E|].
specialize (IHp1 _ eq_refl _ _ A). specialize (IHp2 _ eq_refl _ _ E); lia.
- destruct (normal_delta p1) as [x|] eqn:X, (normal_delta p2) as [y|] eqn:Y; try discriminate H.
destruct (N.eqb_spec x y); [subst y|discriminate H]. injection H as <-.
destruct (lookup name (locals st)) as [[w|n m]|], (get_var_imm r st) as [[w'|n' m']|]; try discriminate E.
destruct (word_cmp _ w w'); [destruct (evaluate (p1,st)) as [o u] eqn:R|destruct (evaluate (p2,st)) as [o u] eqn:R];
apply normal_cut in E as [Z C]; subst o; [specialize (IHp1 _ eq_refl _ _ R)|specialize (IHp2 _ eq_refl _ _ R)]; change (clock st=1+x+clock t); lia.
- destruct (clock st=?0) eqn:C; [discriminate E|]. apply N.eqb_neq in C; injection E as <-.
cbn [clock dec_clock set_clock]; lia.
- eapply IHp; eassumption.
Qed.


Fixpoint comparison_cost {a} (e : crepLang.exp a) : N :=
let total := fold_right (fun x n => comparison_cost x+n) 0 in
match e with
| crepLang.Load x | crepLang.Load32 x | crepLang.LoadByte x => comparison_cost x
| crepLang.Op _ xs | crepLang.Crepop _ xs => total xs
| crepLang.Cmp _ l r => comparison_cost l+(comparison_cost r+1)
| crepLang.Shift _ l r => comparison_cost l+comparison_cost r
| _ => 0 end.
Definition comparisons {a} := fold_right (fun x n => @comparison_cost a x+n) 0.
Definition line_delta {a} (ps : list (prog a)) := normal_delta (nested_seq ps).
Lemma append_delta {a} (ps qs : list (prog a)) x y : line_delta ps=Some x -> line_delta qs=Some y ->
line_delta (ps++qs)=Some (x+y).
Proof.
revert x; induction ps as [|p ps IH]; intros x A B.
- injection A as <-; exact B.
- cbn [app]; change (line_delta (p::ps)) with (match normal_delta p,line_delta ps with Some u,Some v=>Some(u+v)|_,_=>None end) in A.
change (line_delta (p::(ps++qs))) with (match normal_delta p,line_delta (ps++qs) with Some u,Some v=>Some(u+v)|_,_=>None end).
destruct (normal_delta p) as [k|], (line_delta ps) as [m|]; try discriminate A.
injection A as <-; rewrite (IH _ eq_refl B),N.add_assoc; reflexivity.
Qed.
Lemma assignments_delta {a} k tmp (es : list (loopLang.exp a)) :
line_delta (crep_to_loop.MAPi_from k (fun n => Assign (tmp+n)) es)=Some 0.
Proof. revert k; induction es as [|e es IH]; intro k; [reflexivity|].
change (match line_delta (crep_to_loop.MAPi_from (k+1) (fun n=> Assign (tmp+n)) es)
with Some x=>Some (0+x) | None=>None end=Some 0).
now rewrite IH.
Qed.
Definition emitted_price {a} (e : crepLang.exp a) := forall ct tmp l ps le next live,
compile_exp ct tmp l e=(ps,(le,(next,live))) -> line_delta ps=Some (comparison_cost e).
Lemma emitted_list_price {a} es : Forall (@emitted_price a) es -> forall ct tmp l ps les next live,
compile_exps ct tmp l es=(ps,(les,(next,live))) -> line_delta ps=Some (comparisons es).
Proof.
intro all; induction all as [|e es H IH T]; intros ct tmp l ps les next live run.
- injection run as <- <- <- <-; reflexivity.
- cbn [compile_exps] in run. destruct (compile_exp ct tmp l e) as [p [v [tmp1 l1]]] eqn:X.
destruct (compile_exps ct tmp1 l1 es) as [q [vs [tmp2 l2]]] eqn:Y.
injection run as <- <- <- <-; apply append_delta; [exact (H _ _ _ _ _ _ _ X)|exact (T _ _ _ _ _ _ _ Y)].
Qed.
Theorem compiled_expression_price {a} (e : crepLang.exp a) : emitted_price e.
Proof.
induction e as [w|v|e IH|e IH|e IH|g|op es IH|op es IH|c e1 e2 IH1 IH2|sh e1 e2 IH1 IH2| |]
using crepProps.cexp_nested_ind; intros ct tmp l ps le next live run; cbn [compile_exp] in run;
try rewrite compile_exps_nested in run; try solve [injection run as <- <- <- <-; reflexivity].
all: repeat match type of run with
| context [compile_exp ?ct ?tmp ?l ?e] => destruct (compile_exp ct tmp l e) as [?p [?v [?n ?live]]] eqn:?
| context [compile_exps ?ct ?tmp ?l ?es] => destruct (compile_exps ct tmp l es) as [?p [?vs [?n ?live]]] eqn:?
end.
- injection run as <- <- <- <-; eapply IH; eassumption.
- injection run as <- <- <- <-. cbn [comparison_cost]. rewrite <- (N.add_0_r (comparison_cost e)). eapply append_delta; [eapply IH; eassumption|reflexivity].
- injection run as <- <- <- <-. cbn [comparison_cost]. rewrite <- (N.add_0_r (comparison_cost e)). eapply append_delta; [eapply IH; eassumption|reflexivity].
- injection run as <- <- <- <-. eapply emitted_list_price; eassumption.
- destruct op; cbn [compile_crepop] in run. destruct (decide (target ct=ARMv7)); injection run as <- <- <- <-.
all: change (comparison_cost (crepLang.Crepop crepLang.Mul es)) with (comparisons es);
rewrite <- (N.add_0_r (comparisons es)); eapply append_delta; [eapply emitted_list_price; eassumption|].
all: change 0 with (0+0); eapply append_delta; [apply assignments_delta|reflexivity].
- injection run as <- <- <- <-. unfold prog_if. cbn [comparison_cost]. apply append_delta; [eapply IH1; eassumption|].
apply append_delta; [eapply IH2; eassumption|reflexivity].
- injection run as <- <- <- <-. apply append_delta; [eapply IH1|eapply IH2]; eassumption.
Qed.

Lemma expression_clock_witness {a F} ps price (s : crepSem.state a F) t ctxt l ck st :
line_delta ps=Some price -> rels s t ctxt l ->
evaluate (nested_seq ps,set_clock (clock t+ck) t)=(None,st) ->
crepSem.clock s=clock st -> ck=price.
Proof.
intros P [[_ [_ [same _]]] _] E final.
pose proof (normal_delta_exact _ _ P _ _ E) as exact_price.
cbn [set_clock clock] in exact_price; lia.
Qed.
End Qz1fa.

Module Qz1fb.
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

Import Qz1fa.

Fixpoint loop_block_ticks {a} (p : loopLang.prog a) : option N :=
match p with
| Seq l r => match loop_block_ticks l,loop_block_ticks r with
| Some x,Some y => Some (x+y) | _,_=>None end
| If _ _ _ l r _ => match loop_block_ticks l,loop_block_ticks r with
| Some x,Some y => Some (1+N.max x y) | _,_=>None end
| Mark q => loop_block_ticks q
| Loop _ _ _ | Call _ _ _ _ => None
| Tick => Some 1
| _ => Some 0 end.
Lemma live_cut_ticks {a F} live r (s t : state a F) o :
cut_res live (r,s)=(o,t) -> clock s<=1+clock t.
Proof.
destruct r; [intros [= <- <-]; lia|]. cbn [cut_res IS_SOME]. destruct (cut_state live s) as [u|] eqn:C.
- apply cut_state_clock in C; destruct (clock u =? 0); intros [= <- <-]; cbn [clock set_locals dec_clock set_clock]; lia.
- intros [= <- <-]; lia.
Qed.
Theorem loop_block_bound {a F} (p : prog a) b : loop_block_ticks p=Some b ->
forall (s : state a F) r t, evaluate (p,s)=(r,t) -> clock s<=b+clock t.
Proof.
revert b; induction p; intros b P st obs final E; cbn [loop_block_ticks] in P; try discriminate P.
all: try match type of P with Some _=Some _ => injection P as <- end.
all: rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
all: try solve [
repeat match type of E with context [match ?x with _ => _ end] => destruct x eqn:? end;
first [pose proof (sh_mem_op_clock _ _ _ _ _ _ E); lia | idtac];
try (injection E as <- <-);
repeat match goal with
| H : mem_store _ _ _ = Some _ |- _ => apply mem_store_clock in H
| H : cut_state _ _ = Some _ |- _ => apply cut_state_clock in H
| H : loop_arith _ _ = Some _ |- _ => apply loop_arith_clock in H
end;
cbn [clock dec_clock set_clock set_locals set_memory set_ffi set_var set_vars set_globals call_env]; lia].
- destruct (loop_block_ticks p1) as [x|] eqn:X,(loop_block_ticks p2) as [y|] eqn:Y; try discriminate P.
injection P as <-; rewrite fcl_evaluate in E; destruct (evaluate (p1,st)) as [r u] eqn:L.
specialize (IHp1 _ eq_refl _ _ _ L). destruct r; [injection E as <- <-; lia|].
specialize (IHp2 _ eq_refl _ _ _ E); lia.
- destruct (loop_block_ticks p1) as [x|] eqn:X,(loop_block_ticks p2) as [y|] eqn:Y; try discriminate P.
injection P as <-; change (clock st<=1+N.max x y+clock final).
destruct (lookup _ _) as [[w|addr off]|], (get_var_imm r st) as [[w'|addr' off']|]; try (injection E as <- <-; lia).
destruct (word_cmp _ w w'); [destruct (evaluate (p1,st)) as [res u] eqn:R|destruct (evaluate (p2,st)) as [res u] eqn:R];
apply live_cut_ticks in E; [specialize (IHp1 _ eq_refl _ _ _ R)|specialize (IHp2 _ eq_refl _ _ _ R)]; lia.
- eapply IHp; eassumption.
Qed.

Definition simulation_within {a F} (p : crepLang.prog a) (s : crepSem.state a F) budget :=
forall res s1 t ctxt l, crepSem.evaluate (p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck u, ck<=budget /\
evaluate (compile ctxt l p,set_clock (clock t+ck) t)=(nc_res res,u) /\
state_rel s1 u /\ mem_rel (crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel (crepSem.globals s1) (globals u) /\ code_rel ctxt (crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.

Theorem compiled_block_simulation {a F} (p : crepLang.prog a) (s : crepSem.state a F) res s1 t ctxt l b :
crepSem.evaluate (p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
loop_block_ticks (compile ctxt l p)=Some b ->
exists ck u, crepSem.clock s+ck<=b+crepSem.clock s1 /\ ck<=b /\
evaluate (compile ctxt l p,set_clock (clock t+ck) t)=(nc_res res,u) /\
state_rel s1 u /\ mem_rel (crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel (crepSem.globals s1) (globals u) /\ code_rel ctxt (crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.
Proof.
intros run ok R price. pose proof (rels_clock _ _ _ _ R) as enter.
destruct R as (S & M & G & C & L).
destruct (ncompile_correct p s res s1 t ctxt l (conj run (conj ok (conj S (conj M (conj G (conj C L)))))))
as (ck & r & u & exec & S1 & M1 & G1 & C1 & -> & post).
pose proof (loop_block_bound _ _ price _ _ _ exec) as bound. cbn [clock set_clock] in bound.
assert (leave : crepSem.clock s1=clock u) by apply S1.
pose proof (crepSem.evaluate_clock _ _ _ _ run) as spent. exists ck,u. split; [lia|]. split; [lia|].
repeat (split; [assumption|]); exact post.
Qed.

Lemma reflected_simulation {a F} (p : crepLang.prog a) (s : crepSem.state a F) budget :
(forall ctxt l, exists b, loop_block_ticks (compile ctxt l p)=Some b /\ b<=budget) ->
simulation_within p s budget.
Proof.
intros calc res s1 t ctxt l run ok R. destruct (calc ctxt l) as [b [P B]].
destruct (compiled_block_simulation _ _ _ _ _ _ _ _ run ok R P) as (ck & u & spent & enough & rest).
exists ck,u; split; [lia|exact rest].
Qed.
End Qz1fb.

Module Qz1fc.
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

Import Qz1fa.

Import Qz1fb.
Lemma normal_to_block {a} (p : prog a) b : normal_delta p=Some b -> loop_block_ticks p=Some b.
Proof.
revert b. induction p; intros b H; cbn [normal_delta] in H; cbn [loop_block_ticks]; try discriminate; try exact H.
- destruct (normal_delta p1) as [m|], (normal_delta p2) as [y|]; try discriminate H.
rewrite (IHp1 _ eq_refl),(IHp2 _ eq_refl); exact H.
- destruct (normal_delta p1) as [m|], (normal_delta p2) as [y|]; try discriminate H.
destruct (N.eqb_spec m y); [subst|discriminate H].
rewrite (IHp1 _ eq_refl),(IHp2 _ eq_refl),N.max_id; exact H.
- now apply IHp.
Qed.
Definition emitted_block {a} (ps : list (prog a)) := loop_block_ticks (nested_seq ps).
Lemma emitted_append {a} (ps qs : list (prog a)) x y : emitted_block ps=Some x -> emitted_block qs=Some y ->
emitted_block (ps++qs)=Some (x+y).
Proof.
revert x; induction ps as [|p ps IH]; intros x A B; [injection A as <-; exact B|].
cbn [app]. change (match loop_block_ticks p,emitted_block ps with Some u,Some v=>Some(u+v)|_,_=>None end=Some x) in A.
change (match loop_block_ticks p,emitted_block (ps++qs) with Some u,Some v=>Some(u+v)|_,_=>None end=Some (x+y)).
destruct (loop_block_ticks p) as [k|],(emitted_block ps) as [m|]; try discriminate A.
injection A as <-; rewrite (IH _ eq_refl B),N.add_assoc; reflexivity.
Qed.
Lemma prefix_expression {a} ctxt tmp l (e : crepLang.exp a) ps le ntmp nl tail n :
compile_exp ctxt tmp l e=(ps,(le,(ntmp,nl))) -> emitted_block tail=Some n ->
emitted_block (ps++tail)=Some (comparison_cost e+n).
Proof. intros E T; apply emitted_append; [apply normal_to_block; exact (compiled_expression_price e _ _ _ _ _ _ _ E)|exact T]. Qed.
Lemma moves_free {a} ns (es : list (loopLang.exp a)) : emitted_block (MAP2 Assign ns es)=Some 0.
Proof. revert es; induction ns as [|n ns IH]; intros [|e es]; try reflexivity.
change (match emitted_block (MAP2 Assign ns es) with Some k=>Some(0+k)|None=>None end=Some 0).
now rewrite IH.
Qed.

Fixpoint crep_block_ticks {a} (p : crepLang.prog a) : option N :=
match p with
| crepLang.Dec _ e q => option_map (N.add (comparison_cost e)) (crep_block_ticks q)
| crepLang.Assign _ e | crepLang.StoreGlob _ e | crepLang.ShMem _ _ e => Some (comparison_cost e)
| crepLang.Store x y | crepLang.Store32 x y | crepLang.StoreByte x y => Some (comparison_cost x+comparison_cost y)
| crepLang.Seq l r => match crep_block_ticks l,crep_block_ticks r with Some x,Some y=>Some(x+y)|_,_=>None end
| crepLang.If e l r => match crep_block_ticks l,crep_block_ticks r with
Some x,Some y=>Some(comparison_cost e+(1+N.max x y)) |_,_=>None end
| crepLang.While _ _ | crepLang.Call _ _ _ => None
| crepLang.Return es => Some (comparisons es)
| crepLang.Tick => Some 1
| _ => Some 0 end.

Lemma block_translation {a} (p : crepLang.prog a) b : crep_block_ticks p=Some b ->
forall ctxt l, exists k, loop_block_ticks (compile ctxt l p)=Some k /\ k<=b.
Proof.
revert b; induction p; intros b H ct live; cbn [crep_block_ticks] in H; try discriminate.
all: cbn [compile]; try solve [injection H as <-; eexists; split; [reflexivity|lia]].
all: repeat match goal with
| |- context [match compile_exp ?ct ?n ?l ?e with _ => _ end] => destruct (compile_exp ct n l e) as [?ps [?le [?nt ?nl]]] eqn:?
| |- context [match compile_exps ?ct ?n ?l ?es with _ => _ end] => destruct (compile_exps ct n l es) as [?ps [?le [?nt ?nl]]] eqn:?
| |- context [match FLOOKUP ?m ?v with _ => _ end] => destruct (FLOOKUP m v) eqn:?
| |- context [match OPT_MMAP ?f ?es with _ => _ end] => destruct (OPT_MMAP f es) eqn:?
end.
all: try solve [eexists; split; [reflexivity|lia]].
- destruct (crep_block_ticks p) as [price|] eqn:Q; [|discriminate H]. injection H as <-.
match goal with |- context [compile ?ctx ?live p] => destruct (IHp price eq_refl ctx live) as [k [K B]] end.
cbn [loop_block_ticks]; rewrite K.
match goal with E : compile_exp _ _ _ _=_ |- _ => rewrite (normal_to_block _ _ (compiled_expression_price _ _ _ _ _ _ _ _ E)) end.
eexists; split; [reflexivity|lia].
- injection H as <-. exists (comparison_cost e); split; [|lia].
rewrite <- (N.add_0_r (comparison_cost e)); eapply prefix_expression; [eassumption|reflexivity].
- injection H as <-. exists (comparison_cost e+comparison_cost e0); split; [|lia].
eapply prefix_expression; [eassumption|rewrite <- (N.add_0_r (comparison_cost e0)); eapply prefix_expression; [eassumption|reflexivity]].
- injection H as <-. exists (comparison_cost e+comparison_cost e0); split; [|lia].
eapply prefix_expression; [eassumption|rewrite <- (N.add_0_r (comparison_cost e0)); eapply prefix_expression; [eassumption|reflexivity]].
- injection H as <-. exists (comparison_cost e+comparison_cost e0); split; [|lia].
eapply prefix_expression; [eassumption|rewrite <- (N.add_0_r (comparison_cost e0)); eapply prefix_expression; [eassumption|reflexivity]].
- injection H as <-. exists (comparison_cost e); split; [|lia].
rewrite <- (N.add_0_r (comparison_cost e)); eapply prefix_expression; [eassumption|reflexivity].
- destruct (crep_block_ticks p1) as [x|],(crep_block_ticks p2) as [y|]; try discriminate H.
injection H as <-. destruct (IHp1 _ eq_refl ct live) as [m [M A]],(IHp2 _ eq_refl ct live) as [n [N B]].
cbn [loop_block_ticks]; rewrite M,N; eexists; split; [reflexivity|lia].
- destruct (crep_block_ticks p1) as [x|],(crep_block_ticks p2) as [y|]; try discriminate H.
injection H as <-. destruct (IHp1 _ eq_refl ct live) as [m [M A]],(IHp2 _ eq_refl ct live) as [n [N B]].
exists (comparison_cost e+(1+N.max m n)); split; [|change (comparison_cost e+(1+N.max m n)<=comparison_cost e+(1+N.max x y)); pose proof (N.max_le_compat _ _ _ _ A B); lia]. eapply prefix_expression; [eassumption|].
unfold emitted_block; cbn [nested_seq loop_block_ticks]; rewrite M,N. rewrite N.add_0_r; reflexivity.
- injection H as <-. exists (comparisons l); split; [|lia]. rewrite <- (N.add_0_r (comparisons l)).
apply emitted_append; [apply normal_to_block; eapply emitted_list_price; [apply Forall_forall; intros; apply compiled_expression_price|eassumption]|].
change 0 with (0+0); apply emitted_append; [apply moves_free|reflexivity].
- injection H as <-. exists (comparison_cost e); split; [|lia].
rewrite <- (N.add_0_r (comparison_cost e)); eapply prefix_expression; [eassumption|reflexivity].
Qed.
Theorem source_block_simulation {a F} (p : crepLang.prog a) b : crep_block_ticks p=Some b ->
forall s : crepSem.state a F, simulation_within p s b.
Proof. intros checked s; apply reflected_simulation; exact (block_translation p b checked). Qed.
End Qz1fc.

Module Qz1fd.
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

Import Qz1fa.

Import Qz1fb.
Section Grades.
Context {a : N} {F : Type}.
Definition sequence_price (c : crepLang.prog a) (s : crepSem.state a F) (first : N)
(next : crepSem.state a F -> N) :=
match crepSem.evaluate (c,s) with (None,u)=>first+next u | _=>first end.

Theorem sequence_simulation c1 c2 s m n :
simulation_within c1 s m ->
(forall u, crepSem.evaluate (c1,s)=(None,u) -> simulation_within c2 u (n u)) ->
simulation_within (crepLang.Seq c1 c2) s (sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H.
rewrite crepSem.fcl_evaluate in H.
destruct (crepSem.evaluate (c1,s)) as [r1 st] eqn:E1.
assert (ok : r1<>Some crepSem.Error) by (intros ->; injection H as <- _; exact (Hne eq_refl)).
destruct (first r1 st t ctxt l E1 ok Hr) as (ck1 & t1 & B1 & T1 & R1 & R2 & R3 & R4 & P1).
destruct r1 as [r|].
- injection H as <- <-. exists ck1,t1; split; [exact B1|]. split.
+ cbn [compile]; rewrite ev_Seq,T1. destruct r; reflexivity.
+ repeat (split; [assumption|]); exact P1.
- cbn [nc_res nc_post] in T1,P1.
destruct (next st eq_refl res s1 t1 ctxt l H Hne (conj R1 (conj R2 (conj R3 (conj R4 P1)))))
as (ck2 & t2 & B2 & T2 & S1 & S2 & S3 & S4 & P2).
exists (ck1+ck2),t2; split; [lia|]. split.
+ assert (ok1 : (None : option (result a))<>Some TimeOut) by discriminate.
pose proof (evaluate_add_clock_eq _ _ _ _ ck2 (conj T1 ok1)) as T.
rewrite set_clock_set_clock in T; cbn [clock set_clock] in T; rewrite <-N.add_assoc in T.
cbn [compile]; rewrite ev_Seq,T; exact T2.
+ repeat (split; [assumption|]); exact P2.
Qed.
End Grades.
End Qz1fd.

Module Qz1fe.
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

Import Qz1fa.

Import Qz1fb.
Section Grades.
Context {a : N} {F : Type}.
Definition branch_price (s : crepSem.state a F) e (yes no : N) :=
match crepSem.eval s e with
| Some (panSem.Word w) => comparison_cost e + (if negb (bool_decide (w=n2w 0)) then yes else no) + 1
| _ => 0 end.
Theorem branch_simulation (s : crepSem.state a F) e c1 c2 m n :
simulation_within c1 s m -> simulation_within c2 s n ->
simulation_within (crepLang.If e c1 c2) s (branch_price s e m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H. unfold branch_price.
destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|injection H as <- _; congruence].
set (c := if negb (bool_decide (w = n2w 0)) then c1 else c2) in H.
pose proof Hr as before. destruct Hr as (R1 & R2 & R3 & R4 & R5).
cbn [compile].
destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [np [le [tmp nl]]] eqn:C.
destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
destruct (comp_exp_preserves_eval s e _ t ctxt (vmax ctxt + 1) l np le tmp nl
(conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn [wlab_wloc] in Hle.
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np R5 Ok S5) as Hl'.
set (st' := set_var tmp (Word w) st).
assert (Hr' : rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert (choose : simulation_within c s (if negb (bool_decide (w=n2w 0)) then m else n)).
{ unfold c; destruct (negb _); assumption. }
destruct (choose res s1 st' ctxt l H Hne Hr')
as (ck2 & t1 & B & T & Q1 & Q2 & Q3 & Q4 & P).
assert (Hbr : forall k, evaluate (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (compile ctxt l c1) (compile ctxt l c2) l]),
set_clock (clock t + (ck1 + k)) t) =
let '(r, s0) := cut_res l (evaluate (compile ctxt l c, set_clock (clock st + k) st'))
in match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end).
{ intros k. assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_nested_app _ _ _ _ (ev_add1 _ _ _ _ _ E Hnt k)). cbn [nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _ (Word w)) by (rewrite eval_set_clock; exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn; cbn [evaluate_body].
cbn [set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct (decide (tmp = tmp)) as [_|]; [|congruence]. cbv beta iota zeta.
cbn [word_cmp]. unfold c. destruct (negb _); reflexivity. }
destruct res as [r|].
- exists (ck1 + ck2), t1. split; [lia|]. split.
+ rewrite Hbr. change (clock st) with (clock st'). rewrite T.
destruct r; reflexivity.
+ repeat (split; [assumption|]). exact P.
- cbn [nc_res nc_post] in T, P.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
pose proof (ev_add1 _ _ _ _ _ T Hnt 1) as T1.
exists (ck1 + (ck2 + 1)),
(dec_clock (set_locals (inter (locals t1) l) (set_clock (clock t1 + 1) t1))).
split; [lia|]. split.
+ rewrite Hbr. change (clock st) with (clock st'). rewrite T1.
cbn [cut_res IS_SOME]. unfold cut_state. cbn [locals set_clock].
destruct (classical_dec _) as [_|Hn]; [|exfalso; apply Hn; apply P].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with false
by (symmetry; apply N.eqb_neq; cbn [clock set_clock set_locals]; lia) end.
cbv beta iota. apply ev_Skip.
+ split.
{ destruct Q1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold state_rel. loop_cbn.
repeat split; try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
End Qz1fe.

Module Qz1ff.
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

Import Qz1fa.

Import Qz1fb.
Local Open Scope fmap_scope.
Section Grades.
Context {a : N} {F : Type}.
Definition declaration_price (s : crepSem.state a F) v e (body : crepSem.state a F -> N) :=
match crepSem.eval s e with
| Some w => comparison_cost e + body (crepSem.set_locals (crepSem.locals s |+ (v,w)) s)
| None => 0 end.
Theorem declaration_simulation (s : crepSem.state a F) v e prog b :
(forall w, crepSem.eval s e=Some w ->
let u:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s in simulation_within prog u (b u)) ->
simulation_within (crepLang.Dec v e prog) s (declaration_price s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H. unfold declaration_price.
destruct (crepSem.eval s e) as [value|] eqn:Ee; [|injection H as <- _; congruence].
set (sv := crepSem.set_locals (crepSem.locals s |+ (v, value)) s) in H.
destruct (crepSem.evaluate (prog, sv)) as [r0 st0] eqn:Ep. injection H as <- <-.
pose proof Hr as before. destruct Hr as (R1 & R2 & R3 & R4 & R5).
cbn [compile].
destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [p [le [tmp nl]]] eqn:C.
destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
destruct (comp_exp_preserves_eval s e _ t ctxt (vmax ctxt + 1) l p le tmp nl
(conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ p R5 Ok S5) as Hl'.
set (st1 := set_var tmp (wlab_wloc value) st).
assert (Hvt : vmax ctxt < tmp) by lia.
assert (Hr1 : rels sv st1 (dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel; assumption. }
destruct (IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)
as (ck2 & t1 & bound & T & Q1 & Q2 & Q3 & Q4 & P).
exists (ck1 + ck2), t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _ (wlab_wloc value)) by (rewrite eval_set_clock; exact Hle).
cbv beta iota. rewrite set_var_set_clock. change (clock st) with (clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].

assert (Hpost : (r0 = NONE \/ (exists n, r0 = SOME (crepSem.Break n)) \/
(exists n, r0 = SOME (crepSem.Continue n))) ->
locals_rel ctxt l (crepSem.res_var (crepSem.locals st0)
(v, FLOOKUP (crepSem.locals s) v)) (locals t1)).
{ intros Hr0.
assert (P' : locals_rel (dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
by (destruct Hr0 as [->|[[n ->]|[n ->]]]; exact P).
apply (dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct (proj2 (proj2 (proj2 R5)) v pv Hpv) as (n0 & Hn0 & Hn0d & _).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof (lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0) as Hlk.
assert (Hn0t : n0 <> tmp) by (pose proof (proj1 (proj2 R5) _ _ Hn0); lia).
rewrite (unassigned_vars_evaluate_same (compile (dec_ctxt ctxt v tmp) (insert tmp tt l) prog)
(set_clock (clock st1 + ck2) st1) (nc_res r0) t1 n0 (wlab_wloc pv)).
- cbn [set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct (decide (n0 = tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as [->|[[n ->]|[n ->]]]; cbn [nc_res];
[left; reflexivity|right; right; eexists; reflexivity|right; left; eexists; reflexivity]. }
split.
{ cbn [set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct (decide (n0 = tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn [dec_ctxt vmax]; pose proof (proj1 (proj2 R5) _ _ Hn0); lia].
intros v' m Hf. cbn [dec_ctxt vars] in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct (decide (v = v')) as [->|Hne'].
- injection Hf as <-. exact Hn0t.
- intros Heq. apply Hne'. rewrite <- Heq in Hf.
exact (proj1 R5 v v' n0 n0 (conj Hn0 (conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in *. rewrite domain_insert.
right; exact Hn0d. }
destruct r0 as [[]|]; cbn [nc_post]; try exact Logic.I.
- congruence.
- apply Hpost; right; left; eexists; reflexivity.
- apply Hpost; right; right; eexists; reflexivity.
- apply Hpost; left; reflexivity.
Qed.
End Grades.
End Qz1ff.
