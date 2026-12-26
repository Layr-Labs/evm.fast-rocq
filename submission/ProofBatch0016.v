From Candidate Require Import ProofBatch0015 ProofBatch0000 ProofBatch0001 ProofBatch0014.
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
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word word_to_stack stack_rawcall stack_alloc data_to_word labLang stack_to_lab stack_remove stack_names bvl_to_bvi.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop pan_simp panLang pan_globals pan_to_crep crep_arith loop_to_word.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_simpProof pan_globalsProof pan_structsProof pan_to_wordProof pan_to_crepProof loop_to_wordProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From InitE.Guest Require Ast HostMemory.
From InitE.Compilation Require FrontendSimplify FrontendStructs FrontendGlobals FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack RawCalls.
From InitE.InitE Require SourceOrder SourceDeclarations SourceSemantics SourceFacts SourceAllocation Parameters BaselineCompiler.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof stack_rawcallProof word_gcFunctions stack_allocProof stack_namesProof lab_filterProof stack_to_labProof.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.backend.semantics Require wordSem wordConvs stackSem stackProps labSem labProps targetSem backendProps.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts consts_with clock dec_clock code permute_swap stack_swap stack_max.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_call comp_semantics.
From Stdlib Require Setoid.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem.

Module Qz200.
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
Section WhilePrice.
Context {a : N} {F : Type}.
Definition loop_rest (r : option (crepSem.result a)) (more : N) :=
match r with None | Some (crepSem.Continue 0) => more | Some (crepSem.Break 0) => 1 | _ => 0 end.
Variable e : crepLang.exp a.
Variable c : crepLang.prog a.
Variables budget body : crepSem.state a F -> N.
Theorem while_step s limit :
(forall w, crepSem.eval s e=Some (panSem.Word w) -> w<>n2w 0 -> crepSem.clock s<>0 ->
simulation_within c (crepSem.dec_clock s) (body (crepSem.dec_clock s))) ->
(crepSem.eval s e=Some (panSem.Word (n2w 0)) -> comparison_cost e+2<=limit) ->
(forall w r st, crepSem.eval s e=Some (panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate (c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body (crepSem.dec_clock s)+loop_rest r (budget st)<=limit /\
((r=None \/ r=Some (crepSem.Continue 0)) -> simulation_within (crepLang.While e c) st (budget st))) ->
simulation_within (crepLang.While e c) s limit.
Proof.
intros priced_body exit_price iteration_price.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H; rewrite ?crepSem.fcl_evaluate in H.
destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|injection H as <- _; congruence].
assert (Hk : crepSem.clock s = clock t) by apply (rels_clock _ _ _ _ Hr).
assert (Hsub : domain l SUBSET domain (locals t)) by apply Hr.
destruct Hr as (R1 & R2 & R3 & R4 & R5).
cbn [compile].
destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [np [le [tmp nl]]] eqn:C.
destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
destruct (negb (bool_decide (w = n2w 0))) eqn:Ew.
- destruct (crepSem.clock s =? 0) eqn:Ec.
+ (* time out *)
injection H as <- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN (set_locals (inter (locals t) l) t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn [cut_res IS_SOME]. unfold cut_state.
destruct (classical_dec _) as [_|Hn]; [|contradiction].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with true
by (symmetry; apply N.eqb_eq; cbn [clock set_locals]; lia) end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+ (* iterate *)
apply N.eqb_neq in Ec.
set (u := dec_clock (set_locals (inter (locals t) l) t)).
assert (Hru : rels (crepSem.dec_clock s) u ctxt l).
{ split; [unfold u; pose proof R1 as R1'; srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut; exact R5. }
assert (Ee' : crepSem.eval (crepSem.dec_clock s) e = SOME (panSem.Word w))
by (rewrite crepProps.eval_dec_clock; exact Ee).
pose proof Hru as before. destruct Hru as (U1 & U2 & U3 & U4 & U5).
destruct (comp_exp_preserves_eval (crepSem.dec_clock s) e _ u ctxt (vmax ctxt + 1) l np le tmp nl
(conj Ee' (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn [wlab_wloc] in Hle.
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np U5 Ok S5) as Hl'.
set (st' := set_var tmp (Word w) st).
assert (Hr' : rels (crepSem.dec_clock s) st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct (crepSem.evaluate (c, crepSem.dec_clock s)) as [r s1'] eqn:Ecv.
assert (Hrne : r <> SOME crepSem.Error)
by (intros ->; cbn in H; injection H as <- _; congruence).
assert (nw : w<>n2w 0) by (unfold bool_decide in Ew; destruct (decide (w=n2w 0)); cbn in Ew; congruence).
destruct (iteration_price _ _ _ eq_refl nw Ec eq_refl) as [cost next].
destruct (priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')
as (ck2 & t2 & B2 & T & Q1 & Q2 & Q3 & Q4 & P).
set (q:=nc_res r) in T.
pose proof (ev_while_body np le tmp (compile ctxt l c) l u st w ck1 E Hle) as HB.
rewrite Ew in HB.
assert (Htop : forall K, evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0) l])) l, set_clock (clock t + (ck1 + K)) t) =
match (let '(r, s0) := cut_res l (evaluate (Seq (compile ctxt l c) (loopLang.Continue 0),
set_clock (clock st' + K) st')) in
match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end) with
| (NONE, s) => evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0) l])) l, s)
| (SOME (Continue 0), s) => evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0) l])) l, s)
| (SOME (Break 0), s) => cut_res l (NONE, s)
| (res, s) => (exit_loop res, s)
end).
{ intros K. rewrite ev_Loop_eq, cut_entry by (first [exact Hsub|rewrite <- Hk; exact Ec]).
cbv beta iota. change (dec_clock (set_locals (inter (locals t) l) t)) with u.
rewrite HB. reflexivity. }
assert (Hnt : forall r', q = SOME r' -> r' <> TimeOut ->
forall j, evaluate (compile ctxt l c, set_clock (clock st' + (ck2 + j)) st') =
(q, set_clock (clock t2 + j) t2))
by (intros r' -> Hr'' j; apply ev_add1; [exact T|intros Hc; injection Hc as Hc; exact (Hr'' Hc)]).
destruct r as [[ | | k | k | vs | eid | f]|]; subst q.
* congruence.
* (* TimeOut *)
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
* (* Break *)
destruct k as [|k].
-- injection H as <- <-.
exists (ck1 + (ck2 + 1)), (set_locals (inter (locals t2) l) t2). split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite (Hnt (Break 0) eq_refl ltac:(discriminate) 1).
cbn beta iota. cbn [cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. replace (clock st' + ck2) with (clock st' + (ck2 + 0)) by lia.
rewrite (Hnt (Break (N.pos k)) eq_refl ltac:(discriminate) 0). rewrite N.add_0_r, set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
* (* Continue *)
destruct k as [|k].
-- destruct (next ltac:(auto) res s1 t2 ctxt l H Hne
(conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
as (ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists (ck1 + (ck2 + ck3)), t3. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite (Hnt (Continue 0) eq_refl ltac:(discriminate) ck3).
cbn [nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn [compile] in T3.
rewrite C in T3. exact T3. }
repeat (split; [assumption|]). exact P3.
-- injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. replace (clock st' + ck2) with (clock st' + (ck2 + 0)) by lia.
rewrite (Hnt (Continue (N.pos k)) eq_refl ltac:(discriminate) 0). rewrite N.add_0_r, set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
* (* Return *)
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
* (* Exception *)
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
* (* FinalFFI *)
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
* (* NONE *)
destruct (next ltac:(auto) res s1 t2 ctxt l H Hne (conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
as (ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists (ck1 + (ck2 + ck3)), t3. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq.
assert (Hnt0 : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn [cut_res IS_SOME]. cbv beta iota zeta.
cbn [compile] in T3. rewrite C in T3. exact T3. }
repeat (split; [assumption|]). exact P3.
- (* condition false *)
injection H as <- <-.
set (u := set_locals (inter (locals t) l) t).
assert (Hru : rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut; exact R5. }
pose proof Hru as before. destruct Hru as (U1 & U2 & U3 & U4 & U5).
destruct (comp_exp_preserves_eval s e _ u ctxt (vmax ctxt + 1) l np le tmp nl
(conj Ee (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn [wlab_wloc] in Hle.
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np U5 Ok S5) as Hl'.
pose proof (ev_while_body np le tmp (compile ctxt l c) l u st w ck1 E Hle) as HB.
rewrite Ew in HB.
set (st' := set_var tmp (Word w) st).
assert (Hl2 : locals_rel ctxt l (crepSem.locals s) (locals st'))
by (apply locals_rel_insert_gt_vmax; split; [exact Hl'|lia]).
assert (wz : w=n2w 0) by (unfold bool_decide in Ew; destruct (decide (w=n2w 0)); cbn in Ew; congruence).
pose proof Ee as zero_guard; rewrite wz in zero_guard; pose proof (exit_price ltac:(congruence)) as exit_bound.
exists (ck1 + 2), (set_locals (inter (locals st') l) st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace (clock t + (ck1 + 2)) with (clock t + ((ck1 + 1) + 1)) by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change (set_locals (inter (locals t) l) t) with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn [cut_res IS_SOME]. cbv beta iota.
change (set_clock (clock st + 1) (set_var tmp (Word w) st)) with (set_clock (clock st' + 1) st').
apply cut_exit. apply Hl2. }
split; [unfold st'; srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut; exact Hl2.
Qed.
Hypothesis priced_body : forall s, simulation_within c s (body s).
Hypothesis exit_price : forall s, crepSem.eval s e=Some (panSem.Word (n2w 0)) ->
comparison_cost e + 2 <= budget s.
Hypothesis iteration_price : forall s w r st, crepSem.eval s e=Some (panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate (c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e + body (crepSem.dec_clock s) + loop_rest r (budget st) <= budget s.


End WhilePrice.

Section Counted.
Context {a : N} {F : Type} (e : crepLang.exp a) (c : crepLang.prog a).
Variable rank : crepSem.state a F -> N.
Variable body_bound : N.




End Counted.
End Qz200.

Module Qz201.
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
Import Qz1fc.
Local Open Scope fmap_scope.
Section Calls.
Context {a : N} {F : Type}.
Definition priced_execution p (s : crepSem.state a F) budget :=
forall res s1 t ctxt l, crepSem.evaluate (p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck q u, ck<=budget /\
evaluate (compile ctxt l p,set_clock (clock t+ck) t)=(q,u) /\
state_rel s1 u /\ mem_rel (crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel (crepSem.globals s1) (globals u) /\ code_rel ctxt (crepSem.code s1) (code u) /\
q=nc_res res /\ nc_post ctxt l res s1 u.
Lemma execution_price p s b : priced_execution p s b <-> simulation_within p s b.
Proof.
split; intros R res st t ct l H ok entry; destruct (R _ _ _ _ _ H ok entry).
- destruct H0 as (q & u & B & E & S & M & G & C & -> & P).
eexists; exists u; repeat (split; [eassumption|]); exact P.
- destruct H0 as (u & B & E & S & M & G & C & P).
eexists; exists (nc_res res),u; repeat (split; [eassumption|]); auto.
Qed.
Definition call_exit_price {T V P : Type} (kind : option (T * option (V * P))) handler :=
match kind with None=>0 | Some (_,None)=>1 | Some (_,Some _)=>handler+3 end.
Definition call_entry (s : crepSem.state a F) fname es (p : crepLang.prog a) st :=
exists args ns, OPT_MMAP (crepSem.eval s) es=Some args /\
FLOOKUP (crepSem.code s) fname=Some (ns,p) /\ crepSem.clock s<>0 /\
st=crepSem.set_locals (FEMPTY |++ ZIP (ns,args)) (crepSem.dec_clock s).
Theorem reachable_call_simulation (s : crepSem.state a F) caltyp fname argexps callee handler :
(forall p st, call_entry s fname argexps p st -> simulation_within p st callee) ->
(forall rts eid ph p st u, caltyp=Some (rts,Some (eid,ph)) -> call_entry s fname argexps p st ->
crepSem.evaluate (p,st)=(Some (crepSem.Exception eid),u) ->
simulation_within ph (crepSem.set_locals (crepSem.locals s) u) handler) ->
simulation_within (crepLang.Call caltyp fname argexps) s
(comparisons argexps + callee + call_exit_price caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H; rewrite ?crepSem.fcl_evaluate in H.
destruct (OPT_MMAP (crepSem.eval s) argexps) as [args|] eqn:Ea;
[|injection H as <- _; congruence].
destruct (crepSem.lookup_code (crepSem.code s) fname args (LENGTH args))
as [[prog0 newlocals]|] eqn:Elc; [|injection H as <- _; congruence].
unfold crepSem.lookup_code in Elc.
destruct (FLOOKUP (crepSem.code s) fname) as [[ns prog]|] eqn:Ecode; [|discriminate].
destruct (LENGTH ns =? LENGTH args) eqn:Elen; [|discriminate].
destruct (ALL_DISTINCT ns) eqn:Edn; [|discriminate].
cbn [andb] in Elc. injection Elc as <- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct (match caltyp with NONE => false | SOME (rts, _) => negb (ALL_DISTINCT rts) end)
eqn:Ert; [injection H as <- _; congruence|].
pose proof Hr as Hr0. destruct Hr as (R1 & R2 & R3 & R4 & R5).
destruct (proj2 R4 fname ns prog Ecode) as (loc & len & Hf & Hlen & _).
apply N.eqb_eq in Elen.
cbn [compile].
destruct (compile_exps ctxt (vmax ctxt + 1) l argexps) as [p [les [tmp nl]]] eqn:C.
destruct (call_args s t ctxt l argexps args p les tmp nl Hr0 Ea C)
as (ck1 & st2 & Eargs & Hgv & S1 & S2 & S3 & S4 & S5 & Hlles).
assert (fee : ck1<=comparisons argexps).
{ pose proof (Eargs 0) as E. assert (delta : emitted_block (p++MAP2 Assign (gen_temps tmp (LENGTH les)) les)=Some (comparisons argexps)).
{ rewrite <-(N.add_0_r (comparisons argexps)); apply emitted_append; [apply normal_to_block; eapply emitted_list_price; [apply Forall_forall; intros; apply compiled_expression_price|exact C]|apply moves_free]. }
pose proof (loop_block_bound _ _ delta _ _ _ E).
assert (same : clock t=clock st2) by (rewrite <- (rels_clock _ _ _ _ Hr0); apply S1).
cbn [clock set_clock] in *; lia. }
assert (Hdest : find_lab ctxt fname = loc) by (unfold find_lab; rewrite Hf; reflexivity).
rewrite Hdest.
set (lns := GENLIST I len) in *.
set (nargs := gen_temps tmp (LENGTH les)) in *.
set (env := fromAList (ZIP (lns, MAP wlab_wloc args))).
set (nctxt := ctxt_fc (target ctxt) (funcs ctxt) ns lns).
set (body := ocompile nctxt (list_to_num_set lns) prog).
assert (Hlns : LENGTH lns = len) by (unfold lns; apply LENGTH_GENLIST_c).
assert (Hcode2 : lookup loc (code st2) = SOME (lns, body)).
{ destruct (proj2 S4 fname ns prog Ecode) as (loc' & len' & Hf' & Hlen' & Hlook').
rewrite Hf in Hf'. injection Hf' as <- <-. exact Hlook'. }
assert (Hfind : forall k, find_code (SOME loc) (MAP wlab_wloc args) (code (set_clock k st2)) =
SOME (env, body)).
{ intros k. cbn [find_code code set_clock]. rewrite Hcode2.
replace (LENGTH (MAP wlab_wloc args) =? LENGTH lns) with true; [reflexivity|].
symmetry; apply N.eqb_eq. rewrite Hlns, <- Hlen, Elen, !LENGTH_length, length_map.
reflexivity. }
assert (Hgv' : forall k, get_vars nargs (set_clock k st2) = SOME (MAP wlab_wloc args))
by (intros k; rewrite get_vars_set_clock; exact Hgv).
assert (Hk : crepSem.clock s = clock st2) by apply S1.
assert (Hsub : domain l SUBSET domain (locals st2)) by apply S5.
assert (Hseq : forall extra rt1 rt2,
evaluate (nested_seq (p ++ MAP2 Assign nargs les ++ [Call rt1 (SOME loc) nargs rt2]),
set_clock (clock t + (ck1 + extra)) t) =
let '(r, s0) := evaluate (Call rt1 (SOME loc) nargs rt2, set_clock (clock st2 + extra) st2) in
match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _ (Eargs extra)).
cbn [nested_seq]. apply ev_Seq. }
assert (Hrd : forall rts, ALL_DISTINCT rts = true ->
ALL_DISTINCT (rt_vars (vars ctxt) rts (vmax ctxt + 1)) = true)
by (intros rts Hrts; apply all_distinct_ctxt_lookup_all_distinct; split; [exact Hrts|apply R5]).
destruct (crepSem.clock s =? 0) eqn:Eck.
{ (* time out *)
injection H as <- <-. apply N.eqb_eq in Eck.
destruct caltyp as [[rts hdl]|].
- cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN (set_locals (inter (locals st2) l) st2)). split; [cbn [call_exit_price]; lia|]. split.
+ replace ck1 with (ck1 + 0) by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv', Hfind. cbv beta iota. rewrite (Hrd rts Ert). cbn [negb].
cbn [cut_res IS_SOME]. unfold cut_state. cbn [locals set_clock].
destruct (classical_dec _) as [_|Hn]; [|contradiction].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with true
by (symmetry; apply N.eqb_eq; cbn [clock set_clock set_locals]; lia) end.
cbv beta iota. f_equal. apply loop_state_ext; loop_cbn; try reflexivity. lia.
+ split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split; reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn [call_exit_price]; lia|]. split.
+ replace ck1 with (ck1 + 0) by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv', Hfind. cbv beta iota. cbn [IS_SOME].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with true
by (symmetry; apply N.eqb_eq; cbn [clock set_clock set_locals]; lia) end.
cbv beta iota. f_equal. apply loop_state_ext; loop_cbn; try reflexivity. lia.
+ split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split; reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context [crepSem.evaluate (prog, ?sb0)] =>
destruct (crepSem.evaluate (prog, sb0)) as [rb stb] eqn:Eb; set (sb := sb0) in * end.
set (tb := set_clock (clock st2 - 1) (set_locals env st2)).
assert (Hrb : rels sb tb nctxt (list_to_num_set lns)).
{ assert (Hdl : ALL_DISTINCT lns = true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2 (_ & _ & Hm). exact Hm. }
assert (Hm : MAP (crepSem.eval s) argexps = MAP SOME args) by (apply opt_mmap_eq_some; exact Ea).
assert (Hf' : FLOOKUP (funcs ctxt) fname = SOME (loc, LENGTH lns)) by (rewrite Hlns; exact Hf).
assert (HL1 : LENGTH ns = LENGTH lns) by lia.
assert (HL2 : LENGTH args = LENGTH lns) by lia.
destruct (call_preserve_state_code_locals_rel ns lns args s st2 ctxt l fname argexps prog loc
(conj Edn (conj Hdl (conj HL1 (conj HL2
(conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj Ecode (conj Hf' Hm))))))))))))
as (C1 & C2 & C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert (Hrbne : rb <> SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as <- _. congruence. }
assert (entered : call_entry s fname argexps prog sb).
{ exists args,ns; repeat (split; [assumption|]); reflexivity. }
destruct (proj2 (execution_price prog sb callee) (child prog sb entered) rb stb tb nctxt (list_to_num_set lns)
Eb Hrbne Hrb) as (ck2 & q & t1 & B2 & T & Q1 & Q2 & Q3 & Q4 & Eq & P).
assert (Hq : forall j, q <> NONE -> (forall n, q <> SOME (Break n)) ->
(forall n, q <> SOME (Continue n)) -> q <> SOME TimeOut ->
evaluate (body, set_clock (clock st2 - 1 + (ck2 + j)) (set_locals env st2)) =
(q, set_clock (clock t1 + j) t1)).
{ intros j H1 H2 H3 H4.
pose proof (ev_add1 _ _ _ _ _ T H4 j) as T'.
unfold body, ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q; destruct rb as [[]|]; cbn; congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert (Hq0 : q <> NONE -> (forall n, q <> SOME (Break n)) -> (forall n, q <> SOME (Continue n)) ->
evaluate (body, set_clock (clock st2 - 1 + ck2) (set_locals env st2)) = (q, t1)).
{ intros H1 H2 H3. unfold body, ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q; destruct rb as [[]|]; cbn; congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as [[ | | k | k | retvs | eid | f]|]; cbv beta iota in H; subst q.
- congruence.
- (* TimeOut *)
injection H as <- <-. exists (ck1 + ck2), (SOME TimeOut), t1. split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
+ destruct caltyp as [[rts hdl]|]; cbv beta iota zeta; rewrite Hseq.
* cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
rewrite (ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert) Hsub).
rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
* rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
+ split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; reflexivity.
- cbn in H. injection H as <- _. congruence.
- cbn in H. injection H as <- _. congruence.
- (* Return *)
destruct caltyp as [[rts hdl]|].
+ cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
destruct (LENGTH retvs =? LENGTH rts) eqn:Elr; cbn [negb] in H;
[|injection H as <- _; congruence].
destruct (OPT_MMAP (FLOOKUP (crepSem.locals s)) rts) as [vs0|] eqn:Ers;
[|injection H as <- _; congruence].
injection H as <- <-. apply N.eqb_eq in Elr.
destruct (lhss_rel rts _ (locals st2) ctxt l (EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers) Ert S5)
as (nl' & Enl & Lnl & Hdom & Hdist).
assert (Hrv : rt_vars (vars ctxt) rts (vmax ctxt + 1) = nl') by (unfold rt_vars; rewrite Enl; reflexivity).
pose proof (Hq 1 ltac:(discriminate) ltac:(intros n; discriminate)
ltac:(intros n; discriminate) ltac:(discriminate)) as T1.
set (X := set_vars nl' (MAP wlab_wloc retvs)
(set_locals (inter (locals st2) l) (set_clock (clock t1 + 1) t1))).
assert (HX : domain l SUBSET domain (locals X)).
{ intros k0 Hk0. unfold pred_set.IN in *. unfold X. loop_cbn.
rewrite domain_lookup, lookup_alist_insert_any.
destruct (ALOOKUP _ k0); [eexists; reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub, Hk0|exact Hk0]. }
exists (ck1 + (ck2 + 1)), NONE, (dec_clock (set_locals (inter (locals X) l) X)). split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
* cbv beta iota zeta. rewrite Hseq, Hrv.
rewrite (ev_Call_Some_tail loc nargs nl' l st2 (ck2 + 1) _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) Hdist Hsub).
rewrite T1. cbn [nc_res].
replace (LENGTH (MAP wlab_wloc retvs) =? LENGTH nl') with true
by (symmetry; apply N.eqb_eq; rewrite Lnl, <- Elr, !LENGTH_length, length_map; reflexivity).
cbn [negb]. rewrite ev_Skip. fold X.
cbn [cut_res IS_SOME]. unfold cut_state.
destruct (classical_dec _) as [_|Hn]; [|contradiction].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with false
by (symmetry; apply N.eqb_neq; unfold X; cbn [clock set_clock set_locals set_vars]; lia) end.
cbv beta iota. rewrite ev_Skip. reflexivity.
* split; [unfold X; srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn [nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut; exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite <- Elr. reflexivity.
+ injection H as <- <-. exists (ck1 + ck2), (SOME (Result (MAP wlab_wloc retvs))), t1. split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
* cbv beta iota zeta. rewrite Hseq.
rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
* split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; reflexivity.
- (* Exception *)
destruct caltyp as [[rts [[eid' ph]|]]|].
+ cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
set (en := vmax ctxt + 1).
set (cpe := compile ctxt l ph).
set (L2 := inter (locals st2) l).
assert (Hlook : forall k, lookup en (locals (set_var en (Word eid)
(set_locals L2 (set_clock k t1)))) = SOME (Word eid)).
{ intros k. cbn [set_var set_locals locals]. rewrite lookup_insert.
destruct (decide (en = en)); [reflexivity|congruence]. }
destruct (bool_decide (eid = eid')) eqn:Eeq.
* apply bool_decide_spec in Eeq. subst eid'.
set (sh := crepSem.set_locals (crepSem.locals s) stb).
set (th := set_var en (Word eid) (set_locals L2 t1)).
assert (Hrh : rels sh th ctxt l).
{ split; [unfold th, sh; pose proof Q1 as Q1'; srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut; exact S5|unfold en; lia]. }
assert (Hlth : crepSem.eval_lt (ph, sh) (crepLang.Call (SOME (rts, SOME (eid, ph))) fname argexps, s)).
{ pose proof (crepSem.evaluate_clock _ _ _ _ Eb) as Hcb.
unfold crepSem.eval_lt. cbn [fst snd]. left. unfold sh, sb in *.
cbn [crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock] in *. lia. }
destruct (proj2 (execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb) res s1 th ctxt l H Hne Hrh)
as (ck3 & q3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & Eq3 & P3).
assert (Hev : forall E3, evaluate (Seq Tick cpe,
set_var en (Word eid) (set_locals L2 (set_clock (clock t1 + (1 + ck3 + E3)) t1))) =
evaluate (cpe, set_clock (clock th + (ck3 + E3)) th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn [set_var set_locals set_clock clock].
match goal with |- context [(?x =? 0)] =>
replace (x =? 0) with false by (symmetry; apply N.eqb_neq; lia) end.
cbv beta iota.
match goal with |- evaluate (?p, ?x) = evaluate (?p, ?y) =>
replace x with y; [reflexivity|] end.
apply loop_state_ext; unfold th; loop_cbn; try reflexivity. lia. }
destruct q3 as [q3|].
-- exists (ck1 + (ck2 + (1 + ck3 + 0))), (SOME q3), t3. split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
++ cbv beta iota zeta. rewrite Hseq.
rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert) Hsub).
rewrite (Hq (1 + ck3 + 0)) by (try discriminate; intros ?n; discriminate).
cbn [nc_res]. rewrite (ev_handler_if en eid cpe l _ eid (Hlook _)).
unfold bool_decide at 1; destruct (decide (eid = eid)) as [_|Hn]; [|congruence]. cbn [negb].
rewrite Hev. replace (ck3 + 0) with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++ repeat (split; [assumption|]). exact P3.
-- assert (Hres : res = NONE) by (destruct res as [[]|]; cbn in Eq3; congruence).
subst res. cbn [nc_post] in P3.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
pose proof (ev_add1 _ _ _ _ _ T3 Hnt 2) as T3'.
set (Y := set_locals (inter (locals t3) l) t3).
exists (ck1 + (ck2 + (1 + ck3 + 2))), NONE, (set_locals (inter (locals Y) l) Y). split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
++ cbv beta iota zeta. rewrite Hseq.
rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert) Hsub).
rewrite (Hq (1 + ck3 + 2)) by (try discriminate; intros ?n; discriminate).
cbn [nc_res]. rewrite (ev_handler_if en eid cpe l _ eid (Hlook _)).
unfold bool_decide at 1; destruct (decide (eid = eid)) as [_|Hn]; [|congruence]. cbn [negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert (Hs3 : domain l SUBSET domain (locals t3)) by apply P3.
replace (set_clock (clock t3 + 2) t3) with (set_clock (clock (set_clock (clock t3 + 1) t3) + 1)
(set_clock (clock t3 + 1) t3))
by (apply loop_state_ext; loop_cbn; try reflexivity; lia).
rewrite cut_exit by exact Hs3.
replace (set_locals (inter (locals (set_clock (clock t3 + 1) t3)) l) (set_clock (clock t3 + 1) t3))
with (set_clock (clock Y + 1) Y)
by (apply loop_state_ext; unfold Y; loop_cbn; try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in *. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3, Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++ split; [unfold Y; srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn [nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut, locals_rel_cut. exact P3.
* injection H as <- <-.
exists (ck1 + ck2), (SOME (Exception (Word eid))),
(call_env [] (set_var en (Word eid) (set_locals L2 (set_clock (clock t1 + 0) t1)))). split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
-- cbv beta iota zeta. replace (ck1 + ck2) with (ck1 + (ck2 + 0)) by lia. rewrite Hseq.
rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert) Hsub).
rewrite (Hq 0) by (try discriminate; intros ?n; discriminate).
cbn [nc_res]. rewrite (ev_handler_if en eid' cpe l _ eid (Hlook _)).
rewrite Eeq. cbn [negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; reflexivity.
+ cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
injection H as <- <-.
exists (ck1 + ck2), (SOME (Exception (Word eid))),
(call_env [] (set_var (vmax ctxt + 1) (Word eid)
(set_locals (inter (locals st2) l) (set_clock (clock t1 + 0) t1)))). split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
* cbv beta iota zeta. replace (ck1 + ck2) with (ck1 + (ck2 + 0)) by lia. rewrite Hseq.
rewrite (ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert) Hsub).
rewrite (Hq 0) by (try discriminate; intros ?n; discriminate).
cbn [nc_res]. unfold_eval. cbn [set_var set_locals locals]. rewrite lookup_insert.
destruct (decide _) as [_|]; [|congruence]. reflexivity.
* split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; reflexivity.
+ injection H as <- <-. exists (ck1 + ck2), (SOME (Exception (Word eid))), t1. split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
* cbv beta iota zeta. rewrite Hseq.
rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
* split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; reflexivity.
- (* FinalFFI *)
injection H as <- <-. exists (ck1 + ck2), (SOME (FinalFFI f)), t1. split; [try destruct caltyp as [[? [?|]]|]; try destruct hdl; cbn [call_exit_price]; lia|]. split.
+ destruct caltyp as [[rts hdl]|]; cbv beta iota zeta; rewrite Hseq.
* cbn [negb] in Ert. apply Bool.negb_false_iff in Ert.
rewrite (ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _ (Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert) Hsub).
rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
* rewrite (ev_Call_None_tail loc nargs st2 ck2 _ env body (Hgv' _) (Hfind _) ltac:(lia)).
rewrite Hq0 by (try discriminate; intros ?n; discriminate). reflexivity.
+ split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; reflexivity.
- cbn in H. injection H as <- _. congruence.
Qed.


End Calls.
End Qz201.

Module Qz202.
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
Import Qz1fc Qz1fd Qz1fe Qz1ff Qz200 Qz201.
Local Open Scope fmap_scope.
Section ExecutionGrade.
Context {a : N} {F : Type}.
Definition grader := crepLang.prog a -> crepSem.state a F -> N.
Definition call_parts (child : grader) (s : crepSem.state a F) (kind : option (list N * option (word a * crepLang.prog a))) name es :=
match OPT_MMAP (crepSem.eval s) es, FLOOKUP (crepSem.code s) name with
| Some args, Some (ns,p) =>
if crepSem.clock s =? 0 then (0,0) else
let st:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s) in
(child p st,match kind with
| Some (_,Some (eid,h)) =>
match crepSem.evaluate (p,st) with
| (Some (crepSem.Exception ex),u) => if bool_decide (ex=eid) then child h (crepSem.set_locals (crepSem.locals s) u) else 0
| _=>0 end
| _=>0 end)
| _,_ => (0,0) end.
Definition loop_grade (body more : crepSem.state a F -> N) e c (s : crepSem.state a F) :=
match crepSem.eval s e with
| Some (panSem.Word w) =>
if negb (bool_decide (w=n2w 0)) then
if crepSem.clock s =? 0 then 0 else
let st:=crepSem.dec_clock s in
let '(r,u):=crepSem.evaluate (c,st) in
comparison_cost e + body st + loop_rest r (more u)
else comparison_cost e+2
| _ => 0 end.
Fixpoint grade_layer (lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => declaration_price s v e (grade_layer lower q)
| crepLang.Seq q r => sequence_price q s (grade_layer lower q s) (grade_layer lower r)
| crepLang.If e q r => branch_price s e (grade_layer lower q s) (grade_layer lower r s)
| crepLang.While e q => loop_grade (grade_layer lower q) (lower p) e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+bc+call_exit_price k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade (fuel : nat) : grader :=
match fuel with
| Datatypes.O => grade_layer (fun _ _=>0)
| Datatypes.S n => grade_layer (execution_grade n) end.
Definition crep_steps p (s : crepSem.state a F) := execution_grade (N.to_nat (crepSem.clock s)) p s.
Lemma call_grade_sound (lower : grader) s k name es :
(forall p st, crepSem.clock st<crepSem.clock s -> simulation_within p st (lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within (crepLang.Call k name es) s (comparisons es+bc+call_exit_price k hc).
Proof.
intros small. destruct (call_parts lower s k name es) as [bc hc] eqn:parts.
apply reachable_call_simulation.
- intros p st (args & ns & A & L & fuel & ->).
unfold call_parts in parts; rewrite A,L in parts.
pose proof fuel as positive; apply N.eqb_neq in fuel; rewrite fuel in parts; injection parts as <- _.
apply small; cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]; lia.
- intros rts eid h p st u -> (args & ns & A & L & fuel & ->) run.
unfold call_parts in parts; rewrite A,L in parts; pose proof fuel as positive; apply N.eqb_neq in fuel.
rewrite fuel,run in parts; unfold bool_decide in parts; destruct (decide (eid=eid)); [|congruence].
injection parts as _ <-. apply small. pose proof (crepSem.evaluate_clock _ _ _ _ run).
cbn [crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals] in *; lia.
Qed.
Lemma layer_sound (lower : grader) cap :
(forall p st, crepSem.clock st<cap -> simulation_within p st (lower p st)) ->
forall p s, crepSem.clock s<=cap -> simulation_within p s (grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind; intros s lim;
try solve [apply source_block_simulation; reflexivity]; cbn [grade_layer].
- apply declaration_simulation; intros; apply IHp; exact lim.
- apply sequence_simulation; [apply IHp1; assumption|]. intros u E; apply IHp2;
pose proof (crepSem.evaluate_clock _ _ _ _ E); lia.
- apply branch_simulation; [apply IHp1|apply IHp2]; assumption.
- apply (while_step e p (lower (crepLang.While e p)) (grade_layer lower p)).
+ intros; apply IHp; cbn [crepSem.dec_clock crepSem.clock crepSem.set_clock]; lia.
+ intros guard. unfold loop_grade; rewrite guard; unfold bool_decide; destruct (decide (n2w 0=n2w 0)); [cbn; lia|congruence].
+ intros w r st guard nw fuel run; split.
* unfold loop_grade; rewrite guard. unfold bool_decide; destruct (decide (w=n2w 0)); [congruence|].
pose proof fuel as positive; apply N.eqb_neq in fuel; cbn [negb]; rewrite fuel,run; lia.
* intros _; apply small; pose proof (crepSem.evaluate_clock _ _ _ _ run).
cbn [crepSem.dec_clock crepSem.clock crepSem.set_clock] in *; lia.
- pose proof (call_grade_sound lower s o f es ltac:(intros; apply small; lia)) as K. destruct (call_parts lower s o f es); exact K.
Qed.
Lemma execution_grade_sound fuel p s : (N.to_nat (crepSem.clock s)<=fuel)%nat ->
simulation_within p s (execution_grade fuel p s).
Proof.
revert p s; induction fuel as [|fuel IH]; intros p s limit; cbn [execution_grade].
- apply (layer_sound _ 0); [intros; lia|lia].
- apply (layer_sound _ (N.of_nat (Datatypes.S fuel))); [intros; apply IH; lia|lia].
Qed.
Theorem crep_steps_sound p s : simulation_within p s (crep_steps p s).
Proof. apply execution_grade_sound; lia. Qed.
End ExecutionGrade.
End Qz202.

Module Qz203.
Import Base.
Import string.
Import finite_map.

Import panSem.

Import mlstring.
Import ffi.
Import semanticsProps.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs.
Import SourceOrder SourceDeclarations SourceSemantics.
Import Qz1d Qz1f Qz22.
Open Scope N_scope.

(** On the actual guest every struct has already been expressed positionally. *)
Lemma guest_struct_elimination : structured = simplified.
Proof. vm_cast_no_check (eq_refl simplified). Qed.

Lemma structured_context : decs_stcnames [] structured=Some [].
Proof. rewrite guest_struct_elimination,<-simplified_eq,pan_simpProof.decs_stcnames_compile_prog.
exact source_declarations_structs_empty. Qed.

(** The two concrete compiler checkpoints accept exactly the source clock
    already provided, including its unused remainder. *)
Theorem structured_entry input s0 k r t :
evaluate_decls (set_structs [] (sourceInitialState input)) guestAst=Some s0 ->
evaluate (entry_call,set_clock k s0)=(r,t) -> r<>Some panSem.Error ->
exists c0 ct, evaluate_decls (set_structs [] (sourceInitialState input)) structured=Some c0 /\
evaluate (entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t /\ ffi ct=ffi t.
Proof.
intros D E good. rewrite guest_struct_elimination,<-simplified_eq. rewrite <- source_declarations_evaluation in D.
set (initial := set_structs [] (sourceInitialState input)) in *.
assert (start_rel : pan_simpProof.state_rel initial initial (code initial)).
{ split; [unfold initial; reflexivity|]. split; [auto|].
intros f ps p sh lookup. change (FLOOKUP FEMPTY f=Some (ps,(p,sh))) in lookup; discriminate lookup. }
destruct (pan_simpProof.state_rel_evaluate_decls_aux sourceDeclarations initial initial s0 start_rel D) as [c0 [decls rel]].
destruct rel as [R [_ translated]]. exists c0,(set_code (code c0) t). split; [exact decls|].
split; [|split; reflexivity].
replace (set_clock k c0) with (set_code (code c0) (set_clock k s0)) by (rewrite R at 2; destruct s0; reflexivity).
exact (pan_simpProof.compile_correct_aux entry_call (set_clock k s0) r t (code c0) E good translated).
Qed.

Import Qz1de.
Theorem structured_run_for_input input out events n :
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists c0 res ct, evaluate_decls (set_structs [] (sourceInitialState input)) structured=Some c0 /\
evaluate (entry_call,set_clock (source_overhead+n) c0)=(res,ct) /\
source_outcome res out /\ events=io_events (ffi ct).
Proof.
intros price original. destruct (Qz1d.source_run_of_terminating_cost input out events (source_overhead+n) original price)
as (ctx & s0 & r & t & C & D & E & O & obs). rewrite guest_ast_structs_empty in C; injection C as <-.
destruct (structured_entry input s0 _ _ _ D E ltac:(intros ->; exact O)) as (c0 & ct & decls & run & clk & same).
exists c0,r,ct; repeat split; try assumption; now rewrite same.
Qed.
End Qz203.

Module Qz204.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Section ClockedGlobals.
Context {a : N} {ffi_t : Type}.
Implicit Types s t : state a ffi_t.
Definition observe_clock k s start :=
let '(r,t) := evaluate (TailCall start [],set_clock k s) in (r,io_events (ffi t)).
Definition observe_decls k s start ds :=
match decs_stcnames [] ds with Some ctx =>
match evaluate_decls (set_structs ctx s) ds with
| Some entry => Some (observe_clock k entry start) | None => None end
| None => None end.
Lemma clock_observation k s start :
observe_clock k s start=(fst (evaluate (TailCall start [],set_clock k s)),io_events (ffi (snd (evaluate (TailCall start [],set_clock k s))))).
Proof. unfold observe_clock; destruct (evaluate _); reflexivity. Qed.
Lemma observe_permutation k s f g start :
observe_clock k (set_code (fperm_code f g (code s)) s) (fperm_name f g start)=observe_clock k s start.
Proof. unfold observe_clock. change (TailCall (fperm_name f g start) []) with (fperm f g (TailCall start [] : prog a)).
rewrite evaluate_fperm'. destruct (evaluate (TailCall start [],set_clock k s)); reflexivity. Qed.
Lemma observe_locals k s start : observe_clock k s start=observe_clock k (set_locals FEMPTY s) start.
Proof.
rewrite !clock_observation. f_equal; rewrite sc_sl; rewrite !evaluate_unfold; cbn [evaluate_body OPT_MMAP]; cbn beta iota;
rewrite code_sl, clock_sl; destruct (lookup_code _ _ _) as [[p0 [nl rsh]]|]; try reflexivity;
destruct (clock (set_clock k s) =? 0); try reflexivity;
rewrite sl_dec_clock; destruct (fix_clock _ _) as [r st]; destruct r as [[| | | |retv|eid exn|ff]|]; reflexivity.
Qed.
Lemma observe_related k ctxt s t start :
state_rel true ctxt s t -> semantics s start <> Fail -> observe_clock k s start = observe_clock k t start.
Proof.
intros rel good. unfold observe_clock. destruct (evaluate (TailCall start [],set_clock k s)) as [r st] eqn:E.
assert (ok : r<>Some Error) by (intros ->; apply good; eapply semantics_fail_one; rewrite E; reflexivity).
destruct (compile_correct (TailCall start []) (set_clock k s) r ctxt (set_clock k t) st
(conj (sr_set_clock _ _ _ _ k rel) (conj E ok))) as (u & T & R).
cbn [compile MAP List.map] in T. rewrite T,(sr_ffi _ _ _ _ R); reflexivity.
Qed.
Lemma observe_wrapper k s s' start start' body rshape args' body' :
FLOOKUP (code s) start = SOME ([],(Seq body (TailCall start' []),rshape)) ->
FLOOKUP (code s) start' = SOME (args',(body',rshape)) ->
evaluate (body,set_locals FEMPTY s)=(NONE,s') ->
clock s'=clock s -> observe_clock (SUC k) s start=observe_clock k s' start'.
Proof.
intros Hm Hm' Hb Hck.
assert (H0 : evaluate (body, set_clock (clock (set_locals FEMPTY s) - clock s) (set_locals FEMPTY s)) =
(NONE, set_clock 0 s')).
{ apply evaluate_clock_sub. split; [|discriminate]. rewrite Hb. f_equal.
rewrite set_clock_set_clock. cbn [clock set_clock]. rewrite N.add_0_l, <- Hck. symmetry; apply set_clock_id. }
rewrite clock_sl, N.sub_diag in H0.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock_eq body (set_clock 0 (set_locals FEMPTY s)) NONE (set_clock 0 s') k
(conj H0 Hnt)) as HA.
rewrite !clock_set_clock_, N.add_0_l,!set_clock_set_clock in HA.
assert (Hc : code s'=code s) by (pose proof (evaluate_invariants _ _ _ _ Hb) as (_ & _ & _ & _ & _ & _ & Hc & _); exact Hc).
assert (Hsh : forall rv, fst (evaluate (TailCall start' [],set_clock k s'))=Some (Return rv) -> shape_of rv = rshape).
{ intros rv E. destruct (evaluate (TailCall start' [],set_clock k s')) as [o u] eqn:R; cbn in E; subst o.
destruct (tailcall_facts _ _ _ _ R) as (_ & _ & _ & shape).
destruct (shape rv eq_refl) as (vs & b & rsh & EF & Hr). cbn [code set_clock] in EF.
rewrite Hc,Hm' in EF; injection EF as _ _ <-; exact Hr. }
destruct (init_call_step s s' start start' body rshape k Hm Hsh HA) as [X Y].
rewrite !clock_observation,X,Y; reflexivity.
Qed.
Theorem globals_clock_transfer k :
forall (s t : state a ffi_t) start (code0 : list (decl a)) mgs free_addrs tmem tlocals,
is_true (ALL_DISTINCT (MAP FST (functions code0))) /\
t = set_locals tlocals (set_memory tmem (set_memaddrs (memaddrs s UNION free_addrs)
(set_top_addr (top_addr s + mgs)%w s))) /\
code s = FEMPTY /\
globals s = FEMPTY /\
is_true (byte_aligned (top_addr s)) /\
good_dimindex a /\
mgs = (bytes_in_word * n2w (SUM (MAP size_of_shape (dec_shapes code0))))%w /\
free_addrs = addresses (top_addr s) (SUM (MAP size_of_shape (dec_shapes code0))) /\
DISJOINT (memaddrs s) free_addrs /\
(forall addr', addr' IN memaddrs s -> memory s addr' = tmem addr') /\
(top_addr s + mgs)%w NOTIN memaddrs s /\
w2n (bytes_in_word : word a) * SUM (MAP size_of_shape (dec_shapes code0)) < dimword a /\
is_true (EVERY (fun d => is_function d || is_decl d || is_exn_decl d) code0) /\
semantics_decls s start code0 <> Fail ->
observe_decls k s start code0 = observe_decls (SUC k) t start (compile_top code0 start).
Proof.
intros s t start code0 mgs free_addrs tmem tlocals
(Hd & Ht & Hcode & Hglob & Hal & Hg & Hmgs & Hfree & Hdis & Hmem & Hnot & Hbnd & He & Hsem).
remember (SUM (MAP size_of_shape (dec_shapes code0))) as N0 eqn:HN0.
(* the main function *)
destruct (semantics_decls_has_main' s start code0 Hsem) as (body & rshape & Hmain).
rewrite Hcode, FLOOKUP_FUPDATE_LIST_ALOOKUP in Hmain by exact Hd.
destruct (ALOOKUP (functions code0) start) as [x|] eqn:EA; [|discriminate]. injection Hmain as ->.
assert (Hst' : ~ In (new_main_name code0) (MAP FST (functions code0))).
{ intros Hin. apply (new_main_name_correct code0). apply MEM_is_true_In. exact Hin. }
(* the source declarations *)
unfold semantics_decls in Hsem; unfold observe_decls.
rewrite (decs_stcnames_only_functions [] code0 He) in Hsem |- *.
assert (Hfe : is_true (EVERY (fun d => is_function d || is_decl d || is_exn_decl d) (compile_top code0 start))).
{ apply (EVERY_mono (fun d => is_function d || is_exn_decl d)); [|apply compile_top_only_functions_or_exns].
intros [] Hx; cbn in *; congruence. }
rewrite (decs_stcnames_only_functions [] _ Hfe).
destruct (evaluate_decls (set_structs [] s) code0) as [s1|] eqn:Es; [|contradiction Hsem; reflexivity].
cbn beta iota in Hsem.
subst t mgs free_addrs.
set (ctxt0 := {| pan_globals.globals := FEMPTY; globals_size := n2w 0;
max_globals_size := (bytes_in_word * n2w N0)%w |} : context a).
destruct (compile_decs ctxt0 (fperm_decs start (new_main_name code0) (resort_decls code0)))
as [ndecls [nfuns [nexns nctxt]]] eqn:Ec.
set (L := MAP (fun '(x, (y, (z, w))) => (x, (y, (compile nctxt z, w))))
(functions (fperm_decs start (new_main_name code0) code0))).
assert (Hfun : functions (compile_top code0 start) =
(start, ([], (Seq (nested_seq ndecls) (TailCall (new_main_name code0) []), rshape))) :: L).
{ unfold compile_top. rewrite EA. cbn zeta. rewrite dec_shapes_fperm_decs, dec_shapes_resort_decls_def, <- HN0.
fold ctxt0. rewrite Ec. rewrite functions_append.
rewrite (functions_exns nexns) by (rewrite (compile_decs_exns_are_exns _ _ _ _ _ _ Ec); apply EVERY_FILTER_self).
cbn [app functions name params panLang.body fun_decl_return MAP List.map]. f_equal.
apply (compile_top_funs _ _ _ _ _ _ _ _ Ec). }
pose proof (evaluate_decls_exns_wf _ _ _ Es) as (D & F & W).
rewrite evaluate_decls_only_functions_and_exns_SOME.
2: { rewrite (exceptions_compile_top code0 start _ EA).
split; [apply compile_top_only_functions_or_exns|].
split; [exact (compile_top_shape_wf (set_structs [] s) code0 s1 start (conj Es He))|].
split; [exact D|split; [|exact W]].
apply EVERY_In. intros [eid sh] Hin. apply bool_decide_spec.
pose proof (proj1 (EVERY_In _ _) F _ Hin) as X. cbn in X. apply bool_decide_spec in X. exact X. }
cbn beta iota.
set (T1 := set_eshapes _ _).
(* the source declarations, in resorted order *)
rewrite <- (resort_decls_evaluate (set_structs [] s) code0 He) in Es.
unfold resort_decls in Es. rewrite (FILTER_is_name_nil _ He) in Es. cbn [app] in Es.
rewrite !evaluate_decls_append in Es.
destruct (evaluate_decls (set_structs [] s) (FILTER is_exn_decl code0)) as [S1|] eqn:E1;
cbn beta iota in Es; [|discriminate].
rewrite evaluate_decls_append in Es.
destruct (evaluate_decls S1 (FILTER is_decl code0)) as [S2|] eqn:E2; cbn beta iota in Es; [|discriminate].
pose proof (evaluate_decls_only_exn_decls _ _ _ (conj (EVERY_FILTER_self _ _) E1)) as HS1.
pose proof (evaluate_decls_only_functions _ _ _ (conj (EVERY_FILTER_self _ _) Es)) as Hs1.
pose proof (evaluate_decls_functions _ _ _ E2) as Hc2. rewrite functions_FILTER' in Hc2.
pose proof (compile_decs_FILTER_decs _ _ _ _ _ _ Ec) as EcD.
rewrite FILTER_is_decl_fperm, FILTER_is_decl_resort in EcD.
pose proof (w2n_bw Hg) as Hbw.
assert (HsrI : state_rel false ctxt0 S1 (set_locals FEMPTY T1)).
{ rewrite HS1. unfold state_rel, T1, ctxt0.
cbn [locals globals structs code eshapes memory memaddrs sh_memaddrs clock be ffi base_addr top_addr
set_locals set_memory set_memaddrs set_top_addr set_eshapes set_code set_structs
pan_globals.globals max_globals_size].
split; [word_ring|]. split; [intros C; discriminate C|].
split; [reflexivity|split; [reflexivity|]].
split; [rewrite (exceptions_compile_top code0 start _ EA), (proj1 (proj2 (proj2 (exceptions_FILTER_is_function _))));
reflexivity|].
split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
split; [intros v0 val Hv; rewrite Hglob in Hv; discriminate|].
split; [apply FEVERY_FEMPTY|].
split; [intros x Hx; apply IN_UNION; left; exact Hx|].
split; [reflexivity|]. split; [exact Hmem|]. split; [reflexivity|].
split; [intros f vs p r Hf; rewrite Hcode in Hf; discriminate|].
split; [intros v1 v2 sh1 a1 sh2 a2 (_ & Hq1 & _); rewrite Hglob in Hq1; discriminate|].
split.
- intros Hin. apply IN_UNION in Hin as [Hin|Hin]; [exact (Hnot Hin)|].
apply in_addresses in Hin as (i & Hi & Hlt).
assert (E : ((n2w N0 : word a) * bytes_in_word)%w = (n2w i * bytes_in_word)%w).
{ apply (proj1 (WORD_EQ_ADD_LCANCEL (top_addr s) _ _)). rewrite <- Hi. word_ring. }
apply n2w_mul_bw_inj in E; [lia|exact Hg| |].
+ rewrite <- Hbw, N.mul_comm. exact Hbnd.
+ apply (N.le_lt_trans _ (N0 * (dimindex a / 8))); [apply N.mul_le_mono_r; lia|].
rewrite <- Hbw, N.mul_comm. exact Hbnd.
- split; [apply byte_aligned_add; split; [exact Hal|apply byte_aligned_bytes_in_word_mul, Hg]|exact Hg]. }
assert (HD0 : SUM (MAP size_of_shape (dec_shapes (FILTER is_decl code0))) = N0)
by (rewrite (proj1 (proj2 (proj2 (dec_shapes_FILTER code0)))); exact (eq_sym HN0)).
destruct (evaluate_decls_init_globals_lemma S1 (FILTER is_decl code0) S2 ndecls [] [] nctxt ctxt0
(set_locals FEMPTY T1) (addresses (top_addr s) N0)) as (t2 & Et2 & Hr2 & Hck2 & Hff2 & Hlc2 & Hal2).
{ split; [exact E2|]. split; [apply EVERY_FILTER_self|]. split; [exact EcD|]. split; [exact HsrI|].
rewrite HD0. split.
{ f_equal. unfold T1, ctxt0. cbn [top_addr set_locals set_memory set_memaddrs set_top_addr set_eshapes set_code
set_structs globals_size]. word_ring. }
split; [rewrite HS1; exact Hdis|].
split; [intros x Hx; apply IN_UNION; right; exact Hx|].
split; [apply (proj1 aligned_0)|].
split; [rewrite HS1; exact Hcode|].
split; [intros v0 sh addr' (Hq & _); rewrite HS1 in Hq; cbn [globals set_eshapes set_structs] in Hq;
rewrite Hglob in Hq; discriminate|].
exact Hbnd. }
set (start' := new_main_name code0) in *.
set (M := functions (fperm_decs start start' code0)) in *.
assert (HdM : is_true (ALL_DISTINCT (MAP FST M))) by (apply ALL_DISTINCT_fperm_decs, Hd).
assert (HdL : is_true (ALL_DISTINCT (MAP FST L))) by (unfold L; rewrite MAP_FST_compile_fn; exact HdM).
assert (HnM : ALOOKUP M start = NONE).
{ apply ALOOKUP_NONE. intros Hm. apply MEM_is_true_In in Hm. unfold M in Hm.
rewrite MAP_FST_functions_fperm in Hm. apply in_map_iff in Hm as (n & Hn & Hin).
assert (n = start') by (rewrite <- (fperm_name_cancel start start' n), Hn; apply fperm_name_self).
subst n. exact (Hst' Hin). }
assert (HnL : ALOOKUP L start = NONE) by (unfold L; rewrite ALOOKUP_MAP4; cbn; rewrite HnM; reflexivity).
assert (HM' : ALOOKUP M start' = SOME ([], (fperm start start' body, rshape))).
{ unfold M. rewrite <- (fperm_name_self start start') at 2. rewrite ALOOKUP_fperm, EA. reflexivity. }
assert (HL' : ALOOKUP L start' = SOME ([], (compile nctxt (fperm start start' body), rshape)))
by (unfold L; rewrite ALOOKUP_MAP4; cbn beta; rewrite HM'; reflexivity).
assert (HcT1 : code T1 = (FEMPTY |+ (start, ([], (Seq (nested_seq ndecls) (TailCall start' []), rshape)))) |++ L).
{ unfold T1. cbn [code set_eshapes set_code set_structs set_locals set_memory set_memaddrs set_top_addr].
rewrite Hcode, Hfun. reflexivity. }
assert (Hinit : observe_clock (SUC k) T1 start = observe_clock k t2 start').
{ apply (observe_wrapper k T1 t2 start start' (nested_seq ndecls) rshape [] (compile nctxt (fperm start start' body))).
- rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP, HnL by exact HdL; apply FLOOKUP_UPDATE_SAME_.
- rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP, HL' by exact HdL; reflexivity.
- exact Et2.
- exact Hck2. }
rewrite Hinit.
pose proof (semantics_fperm s1 start start' start) as Hsf. rewrite fperm_name_self in Hsf.
pose proof (observe_permutation k s1 start start' start) as Hobs. rewrite fperm_name_self in Hobs.
set (C := fperm_code start start' (code s1)) in Hsf,Hobs.
assert (HC : C = FEMPTY |++ M).
{ unfold C, M. rewrite Hs1. cbn [code set_code]. rewrite Hc2, HS1. cbn [code set_eshapes set_structs].
rewrite Hcode, ?FUPDATE_LIST_nil_, functions_FILTER, fperm_code_FUPDATE_LIST_functions. cbn [FUPDATE_LIST FOLDL]. rewrite fperm_code_FEMPTY.
reflexivity. }
rewrite <- Hobs,(observe_locals k (set_code C s1)). f_equal. apply (observe_related k nctxt).
- assert (HCrel : forall f vs p r, FLOOKUP C f = SOME (vs, (p, r)) ->
FLOOKUP (code t2) f = SOME (vs, (compile nctxt p, r))).
{ intros f vs p r Hf. rewrite HC, FLOOKUP_FUPDATE_LIST_ALOOKUP in Hf by exact HdM.
destruct (ALOOKUP M f) as [y|] eqn:EM; [injection Hf as ->|discriminate].
pose proof (evaluate_invariants _ _ _ _ Et2) as (_ & _ & _ & _ & _ & _ & Hct & _).
rewrite Hct. change (code (set_locals FEMPTY T1)) with (code T1).
rewrite HcT1, FLOOKUP_FUPDATE_LIST_ALOOKUP by exact HdL.
unfold L. rewrite ALOOKUP_MAP4. cbn beta. fold M. rewrite EM. reflexivity. }
pose proof (sr_code_locals false nctxt S2 t2 C Hr2 HCrel) as G.
rewrite Hlc2 in G. rewrite Hs1. exact G.
- rewrite <- semantics_empty_locals, Hsf. exact Hsem.
Qed.


End ClockedGlobals.
End Qz204.

Module Qz205.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qz203 Qz204 Qz1d Qz1f Qz22.
Local Opaque structured simplified guestAst sourceDeclarations.

Definition lowered_initial input mem ls :=
let s := sourceInitialState input in
set_locals ls (set_memory mem (set_memaddrs (memaddrs s UNION addresses (top_addr s) globalsWords)
(set_top_addr (top_addr s+bytes_in_word*n2w globalsWords)%w s))).
Lemma structured_nonfail input : sourceBehaviour input<>Fail ->
semantics_decls (sourceInitialState input) (strlit "main") structured<>Fail.
Proof.
intro src. rewrite guest_struct_elimination,<-simplified_eq.
set (s := sourceInitialState input). assert (rel : pan_simpProof.state_rel s s (code s)).
{ split; [reflexivity|]. split; [auto|]. intros f vs p sh E; discriminate E. }
rewrite <- (pan_simpProof.state_rel_imp_semantics_decls s s sourceDeclarations (strlit "main")).
- rewrite source_declarations_semantics; exact src.
- split; [exact rel|]. split; [exact source_distinct_names|]. split; [reflexivity|]. split; [reflexivity|].
rewrite source_declarations_semantics; exact src.
Qed.
Example structured_global_words : SUM (MAP size_of_shape (dec_shapes structured))=globalsWords.
Proof. vm_compute; reflexivity. Qed.
Lemma structured_names : ALL_DISTINCT (MAP FST (functions structured)).
Proof. rewrite guest_struct_elimination,<-simplified_eq,pan_to_wordProof.function_names_compile_prog. exact source_distinct_names. Qed.
Theorem guest_globals_observe input mem ls k :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
sourceBehaviour input<>Fail ->
observe_decls k (sourceInitialState input) (strlit "main") structured =
observe_decls (SUC k) (lowered_initial input mem ls) (strlit "main") FrontendGlobals.globals.
Proof.
intros memory_ok src. rewrite <-globals_eq.
pose proof (source_globals_allocatable input) as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc; cbn [THE] in alloc. rewrite source_globals_size in alloc.
destruct alloc as (_ & disjoint & outside & fits).
apply (globals_clock_transfer k _ _ _ _ (bytes_in_word*n2w globalsWords)%w
(addresses (top_addr (sourceInitialState input)) globalsWords) mem ls).
split; [exact structured_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute; reflexivity|]. split; [vm_compute; intuition congruence|].
split; [now rewrite structured_global_words|]. split; [now rewrite structured_global_words|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite structured_global_words,N.mul_comm; exact fits|]. split.
- rewrite <-structured_eq; apply pan_structsProof.compile_top_no_names.
- apply structured_nonfail; exact src.
Qed.
Lemma extract_clocked_run {a F} k (s : state a F) start ds r events :
observe_decls k s start ds=Some (r,events) ->
exists ctx entry t, decs_stcnames [] ds=Some ctx /\
evaluate_decls (set_structs ctx s) ds=Some entry /\
evaluate (TailCall start [],set_clock k entry)=(r,t) /\ io_events (ffi t)=events.
Proof.
unfold observe_decls,observe_clock. destruct (decs_stcnames [] ds) as [c|]; [|discriminate].
destruct (evaluate_decls _ ds) as [u|] eqn:D; [|discriminate]. destruct (evaluate _) as [q t] eqn:E.
intro eq; injection eq as <- <-. exists c,u,t; repeat split; assumption.
Qed.
Import Qz1de.
Theorem globals_run_for_input input mem ls out events n :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists ctx s r t,
decs_stcnames [] FrontendGlobals.globals=Some ctx /\
evaluate_decls (set_structs ctx (lowered_initial input mem ls)) FrontendGlobals.globals=Some s /\
evaluate (entry_call,set_clock (SUC (source_overhead+n)) s)=(r,t) /\ source_outcome r out /\ events=io_events (ffi t).
Proof.
intros M price src. destruct (structured_run_for_input input out events n price src) as (c0 & r & ct & D & E & O & obs).
pose proof (guest_globals_observe input mem ls (source_overhead+n) M ltac:(rewrite src; discriminate)) as walk.
assert (priced : observe_decls (source_overhead+n) (sourceInitialState input) (strlit "main") structured = Some (r,events)).
{ unfold observe_decls; rewrite structured_context,D. unfold observe_clock; change (TailCall (strlit "main") []) with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct (extract_clocked_run _ _ _ _ _ _ priced) as (ctx & s & t & C & A & R & same).
exists ctx,s,r,t; repeat split; try assumption; symmetry; exact same.
Qed.
End Qz205.

Module Qz206.
(** Clock-indexed counterparts of the Galette pan_globalsProof simulation.
    The declaration setup follows compile_top_semantics_decls. *)
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qz203 Qz204 Qz1d Qz1f Qz22.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qz205.
Lemma guest_uninlined : FrontendCrep.crep=pan_to_crep.compile_to_crep FrontendGlobals.globals.
Proof. vm_cast_no_check (eq_refl FrontendCrep.crep). Qed.

Definition crep_outcome (r : option (crepSem.result 64)) (out : outcome) :=
match r with Some (crepSem.FinalFFI f) => out=FFI_outcome f
| Some (crepSem.Return _) => out=Success | _ => False end.
Section Entry.
Context {F : Type}.
Lemma crep_run k (s : panSem.state 64 F) (t : crepSem.state 64 F) ds start r final out :
state_rel s t -> ALL_DISTINCT (MAP FST (functions ds)) ->
panSem.code s=alist_to_fmap (functions ds) -> code t=alist_to_fmap (compile_to_crep ds) ->
panSem.locals s=FEMPTY -> EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions ds) ->
size_of_eids ds<dimword 64 -> FDOM (panSem.eshapes s)=FDOM (get_eids_from_decls ds) ->
panSem.evaluate (panLang.Call None start [],panSem.set_clock k s)=(r,final) -> source_outcome r out ->
exists res u, evaluate (Call None start [],set_clock k t)=(res,u) /\ crep_outcome res out /\
panSem.clock final=clock u /\ panSem.ffi final=ffi u.
Proof.
intros Hs Hd Hsc Htc Hsl Hloc Hsz Hfd E O.
set (ctx := mk_ctxt FEMPTY (make_funcs (functions ds)) 0 (get_eids_from_decls ds)).
assert (Hcr : code_rel ctx (panSem.code s) (code t)) by
(rewrite Hsc,Htc; apply mk_ctxt_code_imp_code_rel; split; assumption).
assert (Her : excp_rel (eids ctx) (panSem.eshapes s)) by (apply get_eids_imp_excp_rel; split; assumption).
assert (Hlr : locals_rel ctx (panSem.locals s) (locals t)) by (rewrite Hsl; apply mk_ctxt_imp_locals_rel).
destruct (pc_compile_correct (panLang.Call None start []) (panSem.set_clock k s) r final (set_clock k t) ctx)
as (res & u & run & rel & _ & _ & post).
{ split; [exact E|]. split; [intros ->; exact O|]. split; [unfold state_rel in *; cbn; intuition|].
split; [exact Hcr|]. split; [exact Her|]. split; [exact Hlr|reflexivity]. }
exists res,u. split; [exact run|]. destruct rel as (_ & _ & _ & _ & _ & C & _ & ff & _).
split; [|auto]. destruct r as [[| | | |v|tag value|io]|]; try contradiction; subst res; exact O.
Qed.

Lemma crep_decls_at k (s : panSem.state 64 F) (t : crepSem.state 64 F) ds start ctx s0 r final out :
state_rel (panSem.set_structs [] s) t -> ALL_DISTINCT (MAP FST (functions ds)) ->
panSem.code s=FEMPTY -> code t=alist_to_fmap (compile_to_crep ds) ->
panSem.locals s=FEMPTY -> panSem.eshapes s=FEMPTY ->
EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions ds) ->
EVERY (fun d => is_function d || is_exn_decl d) ds -> size_of_eids ds<dimword 64 ->
panSem.decs_stcnames [] ds=Some ctx -> panSem.evaluate_decls (panSem.set_structs ctx s) ds=Some s0 ->
panSem.evaluate (panLang.Call None start [],panSem.set_clock k s0)=(r,final) -> source_outcome r out ->
exists res u, evaluate (Call None start [],set_clock k t)=(res,u) /\ crep_outcome res out /\
panSem.clock final=clock u /\ panSem.ffi final=ffi u.
Proof.
intros Hs Hd Hsc Htc Hl Hse Hloc Hfe Hsz names D E O.
assert (C : ctx=[]).
{ rewrite panProps.decs_stcnames_only_functions in names; [congruence|].
unfold is_true in *; rewrite EVERY_Forall in *; eapply Forall_impl; [|exact Hfe].
intros []; cbn; congruence. }
subst ctx. pose proof (panProps.evaluate_decls_only_funs_and_exn_decls _ _ _ (conj Hfe D)) as shape.
apply (crep_run k s0 t ds start r final out); try assumption.
all: rewrite shape; cbn [panSem.set_structs panSem.eshapes panSem.code panSem.locals panSem.set_code panSem.set_eshapes]; rewrite ?Hsc,?Hse.
- exact Hs.
- apply fmap_ext; intro name. rewrite FLOOKUP_FEMPTY_FUPDATE_LIST_distinct,FLOOKUP_alist_to_fmap; [reflexivity|].
apply ALL_DISTINCT_iff; exact Hd.
- exact Hl.
- apply functional_extensionality; intro key; apply propositional_extensionality.
rewrite FDOM_FEMPTY_FUPDATE_LIST. unfold get_eids_from_decls; cbv zeta; unfold FDOM.
rewrite FLOOKUP_alist_to_fmap. split.
+ intros Hin E0; apply ALOOKUP_None_iff in E0; apply E0.
rewrite map_fst_MAP2_pair by (rewrite LENGTH_GENLIST'; reflexivity); exact Hin.
+ intro Hn. destruct (in_dec (fun x y => decide (x=y)) key (map fst (exceptions ds))) as [yes|no]; [exact yes|].
exfalso; apply Hn,ALOOKUP_None_iff. rewrite map_fst_MAP2_pair by (rewrite LENGTH_GENLIST'; reflexivity); exact no.
Qed.
End Entry.

Definition guest_crep_initial input mem :=
pan_to_wordProof.crep_state (lowered_initial input mem FEMPTY) FrontendGlobals.globals mem.
Lemma guest_crep_code input mem : code (guest_crep_initial input mem)=alist_to_fmap FrontendCrep.crep.
Proof. unfold guest_crep_initial,pan_to_wordProof.crep_state; cbn [code]; rewrite crep_eq; reflexivity. Qed.
Lemma global_shape_limit : size_of_eids FrontendGlobals.globals < dimword 64.
Proof. vm_compute; reflexivity. Qed.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qz1de.
Theorem crep_run_for_input input mem out events n :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists res u, crepSem.evaluate (crepLang.Call None (strlit "main") [],
crepSem.set_clock (SUC (source_overhead+n)) (guest_crep_initial input mem))=(res,u) /\
crep_outcome res out /\ events=io_events (crepSem.ffi u).
Proof.
intros M price src. destruct (globals_run_for_input input mem FEMPTY out events n M price src)
as (ctx & st & r & final & C & D & E & O & obs).
destruct (crep_decls_at (SUC (source_overhead+n)) (lowered_initial input mem FEMPTY)
(guest_crep_initial input mem) FrontendGlobals.globals (strlit "main") ctx st r final out)
as (res & u & run & out_ok & clocks & fs).
- unfold state_rel; repeat split; reflexivity.
- rewrite <-globals_eq; apply pan_globalsProof.ALL_DISTINCT_compile_top,structured_names.
- reflexivity.
- rewrite guest_crep_code,guest_uninlined; reflexivity.
- reflexivity.
- reflexivity.
- rewrite <-globals_eq; apply pan_globalsProof.compile_top_localised.
- rewrite <-globals_eq; apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact global_shape_limit.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u; split; [exact run|]. split; [exact out_ok|now rewrite <-fs].
Qed.
End Qz206.

Module Qz207.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Definition priced_crep_state {a F} (s : crepSem.state a F) :=
crepSem.set_code (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code s)) s.
Definition guest_loop_context := crep_to_loop.mk_ctxt (ISA riscv_config) FEMPTY (make_funcs FrontendCrep.crep) 0.
Lemma entry_label : find_lab guest_loop_context (strlit "main")=first_name.
Proof. vm_compute; reflexivity. Qed.
Lemma entry_code_relation : code_rel2 guest_loop_context (alist_to_fmap FrontendCrep.crep) (fromAList FrontendLoops.loops).
Proof.
rewrite <-loops_eq. apply (mk_ctxt_code_imp_code_rel2 _ _ (strlit "main") (match ALOOKUP FrontendCrep.crep (strlit "main") with Some (_,p)=>p|_=>crepLang.Skip end)).
split; vm_compute; reflexivity.
Qed.
Definition guest_loop_initial input mem k target_mem :=
loop_state (guest_crep_initial input mem) (ISA riscv_config) FrontendCrep.crep k target_mem.
Definition guest_entry_grade input mem k := crep_steps (crepLang.Call None (strlit "main") [])
(priced_crep_state (crepSem.set_clock k (guest_crep_initial input mem))).
Definition loop_outcome (r : option (loopSem.result 64)) (out : outcome) :=
match r with Some (loopSem.FinalFFI f)=>out=FFI_outcome f | Some (loopSem.Result _)=>out=Success | _=>False end.
Import Qz1de.
Theorem loop_run_for_input input mem target_mem out events n :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
let k:=SUC (source_overhead+n) in
exists ck r u, ck<=guest_entry_grade input mem k /\
evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem (k+ck) target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct (crep_run_for_input input mem out events n source_mem priced src) as (r & u & E & O & obs).
assert (ok : r<>Some crepSem.Error) by (intros ->; exact O).
set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],s)=(r,u)) in E.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as simp.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in simp.
set (t:=guest_loop_initial input mem k target_mem).
assert (R : rels (priced_crep_state s) t guest_loop_context LN).
{ split; [repeat split; reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad; discriminate|].
split.
- change (code_rel2 guest_loop_context (crepSem.code (guest_crep_initial input mem))
(fromAList (compile_prog (ISA riscv_config) FrontendCrep.crep))).
rewrite guest_crep_code,loops_eq; exact entry_code_relation.
- split; [intros x y z m [bad _]; discriminate|]. split; [intros x y bad; discriminate|].
split; [intros x bad; contradiction|intros x y bad; discriminate]. }
destruct (crep_steps_sound _ _ r _ t _ _ simp ok R) as (ck & final & B & run & S & rest).
cbn [compile compile_exps] in run. match type of run with context [gen_temps ?x ?y] => change (gen_temps x y) with (@nil N) in run end.
cbn [MAP2 app nested_seq] in run; rewrite evaluate_Seq_Skip,entry_label in run.
exists ck,(nc_res r),final; split; [exact B|]. split; [exact run|].
split; [destruct r as [[]|]; exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End Qz207.

Module Qz208.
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
Import Qz1fc Qz1fd Qz1fe Qz1ff Qz200 Qz201.
Local Open Scope fmap_scope.
Import Qz202.
Section Segments.
Context {a : N}.
Fixpoint segment_cost (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + segment_cost q
| crepLang.Seq q r => segment_cost q + segment_cost r
| crepLang.If e q r => comparison_cost e + N.max (segment_cost q) (segment_cost r) + 1
| crepLang.While e q => comparison_cost e + 2
| crepLang.Call k name es => comparisons es + match k with
| None=>0 | Some (_,None)=>1 | Some (_,Some (_,h))=>segment_cost h+3 end
| _ => match crep_block_ticks p with Some x=>x|None=>0 end end.
Fixpoint loop_rate (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => loop_rate q
| crepLang.Seq q r | crepLang.If _ q r => N.max (loop_rate q) (loop_rate r)
| crepLang.While e q => N.max (comparison_cost e+segment_cost q) (loop_rate q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => loop_rate h
| _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Variable rate : N.
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
segment_cost p<=rate /\ loop_rate p<=rate.
Definition segment_bound (g : @grader a F) cap := forall p s r u,
crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s <= segment_cost p + rate*(crepSem.clock s-crepSem.clock u).
Lemma cost_chain x y b1 b2 k m n :
m<=k -> n<=m -> x<=b1+rate*(k-m) -> y<=b2+rate*(m-n) ->
x+y<=b1+b2+rate*(k-n).
Proof. intros; replace (k-n) with ((k-m)+(m-n)) by lia; rewrite N.mul_add_distr_l; lia. Qed.
Lemma call_segment lower cap s k name es r u :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> loop_rate (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower (crepLang.Call k name es) s <= segment_cost (crepLang.Call k name es)+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [grade_layer]; unfold call_parts; cbn [segment_cost].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ destruct k as [[vs [[eid h]|]]|]; cbn [call_exit_price]; generalize (rate*(crepSem.clock s-crepSem.clock u)); lia. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid C loops_p ltac:(lia) body_run body_ok) as bound.
assert (paid : lower p sb <= rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u, crepSem.code s=code0 -> loop_rate p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s <= segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u C R cap_ok E ok;
try solve [cbn [segment_cost grade_layer crep_block_ticks]; apply N.le_add_r];
try solve [eapply call_segment; eassumption].
all: cbn [segment_cost grade_layer loop_rate] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t C R cap_ok run ok). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof (IHp1 _ _ _ C ltac:(lia) cap_ok A okay) as left.
destruct o; [injection E as <- <-; lia|].
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ cs ltac:(lia) ltac:(lia) E ok). eapply cost_chain; eassumption.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ C ltac:(lia) cap_ok E ok)|specialize (IHp2 _ _ _ C ltac:(lia) cap_ok E ok)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|generalize (rate*(crepSem.clock s-crepSem.clock u)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [apply N.le_0_l|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st C ltac:(lia) ltac:(lia) body body_ok) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry <= rate*(crepSem.clock s-crepSem.clock st)).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest]; try solve [injection E as <- <-; lia].
all: pose proof (small (crepLang.While e p) _ _ _ cs R ltac:(lia) E ok) as more;
cbn [segment_cost] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> loop_rate p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=segment_cost p+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u C R cap_ok E ok; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok; eapply all; try eassumption; lia.
Qed.
End Segments.
End Qz208.

Module Qz209.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz207 Qz208.
Definition normalized_rate (ds : list (funname * (list N * crepLang.prog 64))) :=
List.fold_right (fun f acc => let p:=crep_arith.simp_prog (snd (snd f)) in
N.max (N.max (segment_cost p) (loop_rate p)) acc) 0 ds.
Lemma normalized_rate_sound ds :
table_rate (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap ds)) (normalized_rate ds).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP ds name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L. induction ds as [|[f [xs q]] ds IH]; [contradiction|].
destruct L as [A|L]; cbn [normalized_rate List.fold_right snd].
- injection A as _ -> ->; lia.
- specialize (IH L); fold (normalized_rate ds); lia.
Qed.
Theorem guest_loop_rate_value : normalized_rate FrontendCrep.crep=185.
Proof. vm_compute; reflexivity. Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (guest_crep_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=185*(k-crepSem.clock u).
Proof.
intros E ok. set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (normalized_rate_sound FrontendCrep.crep) as table.
rewrite guest_loop_rate_value in table.
eapply (crep_steps_bound _ _ table (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)); [|apply N.le_0_l|exact run|exact ok].
unfold priced_crep_state; cbn [crepSem.code crepSem.set_code]. change (crepSem.code s) with (crepSem.code (guest_crep_initial input mem)).
rewrite guest_crep_code; reflexivity.
Qed.
Import Qz1de.
Theorem guest_loop_budget_for_input input mem target_mem out events n :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
let k:=SUC (source_overhead+n) in
exists clock_limit r u, clock_limit<=186*k /\
evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem clock_limit target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros M T price src k.
destruct (loop_run_for_input input mem target_mem out events n M T price src) as (ck & res & v & B & run & O & obs).
destruct (crep_run_for_input input mem out events n M price src) as (r & u & C & out_ok & trace).
assert (ok : r<>Some crepSem.Error) by (intros ->; exact out_ok).
pose proof (guest_entry_grade_bound input mem k r u C ok) as G.
fold k in B,run. exists (k+ck),res,v; split; [lia|auto].
Qed.
End Qz209.

Module Qz20a.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Definition word_outcome (r : option (wordSem.result 64)) (out : outcome) :=
match r with Some (wordSem.FinalFFI f)=>out=FFI_outcome f
| Some (wordSem.Result ret _)=>ret=Loc 1 0 /\ out=Success | _=>False end.
Lemma word_guest_code :
loop_to_wordProof.code_rel (fromAList FrontendLoops.loops) (fromAList FrontendWords.words).
Proof.
intros name pars p L; split.
- rewrite <-words_eq; unfold loop_to_word.compile. apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert (ok : EVERY (fun f => ALL_DISTINCT (fst (snd f))) FrontendLoops.loops).
{ vm_compute; reflexivity. }
rewrite lookup_fromAList in L; apply ALOOKUP_In in L. unfold is_true in ok.
rewrite EVERY_Forall,Forall_forall in ok. exact (ok _ L).
Qed.
Lemma guest_word_state_rel {c} input mem (w : wordSem.state 64 c HostMemory) len :
let s:=guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w) in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP (wordSem.store w) stackLang.CurrHeap=Some (Word (loopSem.base_addr s)) ->
FLOOKUP (wordSem.store w) stackLang.HeapLength=Some (Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList FrontendWords.words -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad; discriminate|]. rewrite code.
change (loop_to_wordProof.code_rel (fromAList (compile_prog (ISA riscv_config) FrontendCrep.crep)) (fromAList FrontendWords.words)).
rewrite loops_eq; exact word_guest_code.
Qed.
Import Qz1de.
Theorem word_run_for_input {c} input mem (w : wordSem.state 64 c HostMemory) out events n :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists k r u, k<=186*SUC(source_overhead+n) /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k w)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct (guest_loop_budget_for_input input mem _ out events n M T price src) as (k & r & u & B & E & O & obs).
set (s:=guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) in *.
assert (ok : r<>Some loopSem.Error) by (intros ->; exact O).
assert (locals_ok : loop_to_wordProof.locals_rel (@LN N) (loopSem.locals (loopSem.set_clock k s)) (wordSem.locals (wordSem.set_clock k w))).
{ split; [split; [intros; exact Logic.I|intros x y [Hx _]; destruct Hx]|].
split; intros ? ? bad; discriminate. }
destruct (loop_to_wordProof.compile_correct (loopLang.Call None (Some first_name) [] None) (loopSem.set_clock k s)
r u (wordSem.set_clock k w) LN (Loc 1 0) (0,0)) as (v & wr & run & ff & post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute; intuition congruence|].
split; [discriminate|intros x Hx; destruct Hx]. }
exists k,wr,v; split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as [[vs|exc|bn|cn| |f|]|]; try contradiction; cbn [loop_outcome] in O.
- destruct post as (_ & -> & _); split; [reflexivity|exact O].
- subst wr; exact O.
Qed.
End Qz20a.

Module Qz20b.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import list_to_set.
Import lastn.
Import option pair.
Import combin.
Import words byte.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import mlstring.
Import ffi.
Import asm.
Import reg_alloc.
Import backend_common stackLang wordLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
Import wordSem wordConvs.
Import consts consts_with clock dec_clock code permute_swap stack_swap.
Import word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof.
Open Scope N_scope.
Import word_to_wordProof.

Import FrontendWords.
Open Scope N_scope.
Lemma optimized_domains {a} wconf (co : asm_config a) w0 col w :
word_to_word.compile wconf co w0=(col,w) -> domain (fromAList w0)=domain (fromAList w).
Proof.
intro Hc. unfold word_to_word.compile in Hc.
pose proof (LENGTH_next_n_oracle (LENGTH w0) (col_oracle wconf)) as Hl.
destruct (next_n_oracle (LENGTH w0) (col_oracle wconf)) as [orc col0]; cbn [fst] in Hl.
assert (Hw : w=MAP (full_compile_single (two_reg_arith co) (reg_count co-(5+LENGTH (avoid_regs co)))
(reg_alg wconf) co) (ZIP(w0,orc))).
{ change (pair col0 (MAP (full_compile_single (two_reg_arith co) (reg_count co-(5+LENGTH (avoid_regs co)))
(reg_alg wconf) co) (ZIP(w0,orc)))=(col,w)) in Hc; congruence. }
rewrite Hw,!domain_fromAList; apply functional_extensionality; intro x; rewrite MAP_fst_compile_ZIP by exact Hl; reflexivity.
Qed.
Theorem optimized_word_run {c F} wconf co col optimized (s : wordSem.state 64 c F) start k r u :
word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->
wordSem.code s=fromAList FrontendWords.words -> wordSem.stack s=[] -> gc_fun_const_ok (gc_fun s) ->
let p:=@wordLang.Call 64 None (Some start) [0] None in
evaluate (p,set_clock k s)=(r,u) -> r<>Some Error ->
exists v, evaluate (p,set_clock k (set_code (fromAList optimized) s))=(r,v) /\
clock v=clock u /\ ffi v=ffi u /\ stack_max v=stack_max u.
Proof.
intros compiled source empty gc p run ok.
assert (Hi : no_install_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_install_code).
assert (Ha : no_alloc_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_alloc_code).
assert (Hm : no_mt_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof (no_mt_code_rel_ext _ _ (conj Hm (code_rel_ext_word_to_word _ _ _ _ _ compiled))) as R.
pose proof (optimized_domains _ _ _ _ _ compiled) as dom.
destruct (panLang_compile_word_to_word_thm (set_clock k s) (fromAList optimized) start) as (perm & ignored & H).
{ cbn [code set_clock gc_fun]; rewrite source; repeat (split; [assumption|]); exact gc. }
cbv zeta in H; fold p in H.
pose proof (permute_swap_lemma3 p (set_clock k s) perm) as swap; rewrite run in swap.
destruct swap as (perm' & stack' & permuted & _).
{ split; [exact ok|]. cbn [code set_clock wordSem.stack]; rewrite empty,source.
repeat split; try assumption; unfold p,no_alloc,no_install; cbn [not_created_subprogs]; repeat split; discriminate. }
rewrite permuted in H. destruct (bool_decide (r=Some Error)) eqn:err; [apply bool_decide_spec in err; contradiction|].
change (set_clock k (set_code (fromAList optimized) s)) with (set_code (fromAList optimized) (set_clock k s)).
destruct (evaluate (p,set_code (fromAList optimized) (set_clock k s))) as [r' v] eqn:target.
destruct H as (-> & clocks & trace & depth). exists v; auto.
Qed.
End Qz20b.

Module Qz20c.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz1de.
Theorem optimized_run_for_input {c} input mem (w : wordSem.state 64 c HostMemory) out events n :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists k r u, k<=186*SUC(source_overhead+n) /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k (wordSem.set_code (fromAList WordPipeline.optimized) w))=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct (word_run_for_input input mem w out events n mem_ok mem_rel initial ret priced src)
as (k & r & u & budget & run & answer & events_ok).
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)
as (v & compiled & clk & trace & depth).
exists k,r,v; split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.
End Qz20c.

Module Qz20d.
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

Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.
Fixpoint block_ticks {a} (p : stackLang.prog a) : option N :=
match p with
| Seq x y => match block_ticks x,block_ticks y with Some m,Some n=>Some (m+n)|_,_=>None end
| If _ _ _ x y => match block_ticks x,block_ticks y with Some m,Some n=>Some (N.max m n)|_,_=>None end
| Loop _ | Call _ _ _ | RawCall _ | JumpLower _ _ _ | Alloc _ | Install _ _ _ _ _
| StoreConsts _ _ _ | StackAlloc _ | stackLang.Halt _ => None
| Tick | ShMemOp _ _ _ => Some 1
| _ => Some 0 end.

Lemma sh_mem_no_halt {a c F} op reg addr (s t : stackSem.state a c F) r :
sh_mem_op op reg addr s=(r,t) -> forall w, r<>Some (Halt w).
Proof.
intros E w; destruct op; cbn [sh_mem_op] in E;
unfold sh_mem_load,sh_mem_load_byte,sh_mem_load16,sh_mem_load32,
sh_mem_store,sh_mem_store_byte,sh_mem_store16,sh_mem_store32 in E;
stk_split E; injection E as <- <-; discriminate.
Qed.
Theorem block_ticks_sound {a c F} (p : stackLang.prog a) b :
block_ticks p=Some b -> forall (s : stackSem.state a c F) r t,
evaluate (p,s)=(r,t) -> clock s<=b+clock t /\ (forall w, r<>Some (Halt w)).
Proof.
revert b; induction p; intros price B input r0 t E; cbn [block_ticks] in B; try discriminate B.
all: try match type of B with Some _=Some _=>injection B as <- end.
all: rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
all: try solve [stk_split E; injection E as <- <-;
try match goal with H : inst _ _=Some _ |- _ => pose proof (proj1 (proj2 (stackProps.inst_const _ _ _ H))) end;
stackProps.stk_fields; (split; [lia|discriminate])].
- destruct (block_ticks p1) as [x|],(block_ticks p2) as [y|]; try discriminate B.
injection B as <-. rewrite fix_clock_evaluate in E.
destruct (evaluate (p1,input)) as [r u] eqn:A; destruct (IHp1 _ eq_refl input _ _ A) as [left no_halt].
destruct r; [injection E as <- <-; split; [lia|exact no_halt]|].
destruct (IHp2 _ eq_refl _ _ _ E) as [right safe]; split; [lia|exact safe].
- destruct (block_ticks p1) as [x|],(block_ticks p2) as [y|]; try discriminate B. injection B as <-.
destruct (get_var n input) as [v|], (get_var_imm r input) as [j|]; try (injection E as <- <-; split; [lia|discriminate]).
destruct (wordSem.word_cmp _ v j) as [[|]|]; [apply (IHp1 _ eq_refl) in E|apply (IHp2 _ eq_refl) in E|injection E as <- <-]; intuition (try discriminate; lia).
- destruct a0. destruct (word_exp _ _) eqn:S; [|injection E as <- <-; split; [lia|discriminate]].
destruct (clock input=?0); [injection E as <- <-; split; [stk_fields; lia|discriminate]|].
split; [pose proof (proj1 (sh_mem_op_const _ _ _ _ _ _ E)); stk_fields; lia|exact (sh_mem_no_halt _ _ _ _ _ _ E)].
Qed.

Definition direct_ticks {a} (p : stackLang.prog a) :=
match p with
| Call None (inl n) None => if n=?wordLang.raise_stub_location then Some 1 else None
| _=>block_ticks p end.
Lemma direct_ticks_sound {a c F} (p : stackLang.prog a) b k (s : stackSem.state a c F) r t :
direct_ticks p=Some b -> lookup wordLang.raise_stub_location (code s)=Some (raise_stub false k) ->
evaluate (p,s)=(r,t) -> clock s<=b+clock t /\ (forall w, r<>Some (Halt w)).
Proof.
destruct p; try solve [intros B _; apply block_ticks_sound; exact B].
destruct o as [ret|],s0 as [name|reg],o0 as [handler|]; try discriminate.
cbn [direct_ticks]. destruct (N.eqb_spec name wordLang.raise_stub_location); [subst|discriminate].
intros [= <-] stub E. rewrite ev_call_none in E; cbn [find_code] in E; rewrite stub in E.
destruct (clock s=?0); [injection E as <- <-; stk_fields; split; [lia|discriminate]|].
rewrite fix_clock_evaluate in E. destruct (evaluate (raise_stub false k,dec_clock s)) as [x u] eqn:run.
assert (B : block_ticks (@raise_stub a false k)=Some 0) by (rewrite raise_stub_F; reflexivity).
destruct (block_ticks_sound _ _ B _ _ _ run) as [spent safe].
destruct (bad_fun_return x); injection E as <- <-; stk_fields; (split; [lia|first [exact safe|discriminate]]).
Qed.

Section CompiledBlocks.
Context {a : N} {c ffi_t : Type}.
Definition bounded_goal (b : N) (ac : asm_config a) (x : wordLang.prog a * wordSem.state a (N*c) ffi_t) : Prop :=
let '(prog0, s) := x in
forall k f f' res s1 (t : stackSem.state a c ffi_t) bs n bs' n' sprog lens,
wordSem.evaluate (prog0, s) = (res, s1) /\ res <> SOME wordSem.Error /\
state_rel ac k f f' s t lens 0 /\
post_alloc_conventions k prog0 /\
flat_exp_conventions prog0 /\
comp ac false prog0 (bs, n) (k, (f, f')) = (sprog, (bs', n')) /\
LENGTH (append bs) <= n /\ n - LENGTH (append bs) <= LENGTH (bitmaps t) /\
isPREFIX (append bs') (DROP (n - LENGTH (append bs)) (bitmaps t)) /\
get_labels sprog SUBSET loc_check (code t) /\
wordLang.max_var prog0 < 2 * f' + 2 * k ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=b /\ evaluate (sprog, set_clock (clock t + ck) t) = (res1, t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Lemma compiled_block_budget b ac (p : wordLang.prog a) (s : wordSem.state a (N*c) ffi_t) :
(forall bs n k f fs sp bs' n', comp ac false p (bs,n) (k,(f,fs))=(sp,(bs',n')) ->
exists d, direct_ticks sp=Some d /\ d<=b) -> bounded_goal b ac (p,s).
Proof.
intros priced k f f' r u t bs n bs' n' sp lens pre.
destruct (comp_correct ac p s k f f' r u t bs n bs' n' sp lens pre) as (ck & v & q & run & post).
destruct pre as (E & ok & R & pac & flat & build & rest).
destruct (priced _ _ _ _ _ _ _ _ build) as (d & calc & B).
assert (stub : lookup wordLang.raise_stub_location (code t)=Some (raise_stub false k)) by (sr_destr R; assumption).
destruct (direct_ticks_sound sp d k (set_clock (clock t+ck) t) q v calc stub run) as [ticks safe].
assert (same : wordSem.clock u=clock v).
{ destruct (bool_decide _) eqn:unequal.
- destruct post as [halt _]; exfalso; eapply safe; exact halt.
- destruct r as [[ret ys|lab value| | | | | | ]|]; cbn in post;
first [exact (proj1 post)|exact (proj1 (proj1 post))|exact (proj2 post)|
destruct post as (x & y & related & rest'); exact (proj1 related)]. }
pose proof (proj1 R) as entry. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)).
exists ck,v,q; split; [cbn [clock set_clock] in ticks; lia|auto].
Qed.
End CompiledBlocks.
End Qz20d.

Module Qz20e.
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
Import Qz20d.
Lemma block_direct {a} (p : stackLang.prog a) n : block_ticks p=Some n -> direct_ticks p=Some n.
Proof. destruct p; cbn [block_ticks direct_ticks]; auto; discriminate. Qed.
Lemma stack_load_ticks {a} regs (p : stackLang.prog a) n :
block_ticks p=Some n -> block_ticks (wStackLoad regs p)=Some n.
Proof. intro Hp; induction regs as [|[r i] rs IH]; [exact Hp|]. cbn [wStackLoad block_ticks]; now rewrite IH,N.add_0_l. Qed.
Lemma register_write1_ticks {a} (g : N->stackLang.prog a) r k f fs n :
(forall v,block_ticks (g v)=Some n) -> block_ticks (wRegWrite1 g r (k,(f,fs)))=Some n.
Proof. intros H; unfold wRegWrite1; destruct (_ <? _); [apply H|]. cbn [block_ticks]; rewrite H,N.add_0_r; reflexivity. Qed.
Lemma register_write2_ticks {a} (g : N->stackLang.prog a) r k f fs n :
(forall v,block_ticks (g v)=Some n) -> block_ticks (wRegWrite2 g r (k,(f,fs)))=Some n.
Proof. intros H; unfold wRegWrite2; destruct (_ <? _); [apply H|]. cbn [block_ticks]; rewrite H,N.add_0_r; reflexivity. Qed.
Lemma move_single_ticks a xy k f fs : block_ticks (@wMoveSingle a xy (k,(f,fs)))=Some 0.
Proof. destruct xy as [[x|x] [y|y]]; reflexivity. Qed.
Lemma move_aux_ticks a xs k f fs : block_ticks (@wMoveAux a xs (k,(f,fs)))=Some 0.
Proof. induction xs as [|x xs IH]; [reflexivity|]. destruct xs; [apply move_single_ticks|].
change (@block_ticks a (Seq (wMoveSingle x (k,(f,fs))) (wMoveAux (p::xs) (k,(f,fs))))=Some 0).
cbn [block_ticks]; rewrite move_single_ticks,IH; reflexivity.
Qed.
Ltac price_registers :=
repeat match goal with
| |- context [let '(_,_) := wReg1 ?r ?kf in _] => destruct (wReg1 r kf) as [? ?]
| |- context [let '(_,_) := wReg2 ?r ?kf in _] => destruct (wReg2 r kf) as [? ?]
| |- context [if ?test then _ else _] => destruct test
end;
repeat first [apply stack_load_ticks | apply register_write1_ticks; intro | apply register_write2_ticks; intro]; reflexivity.
Lemma inst_ticks {a} (i : asm.inst a) k f fs : block_ticks (wInst i (k,(f,fs)))=Some 0.
Proof.
destruct i; cbn [wInst]; try price_registers.
all: repeat match goal with
| x : asm.arith _ |- _ => destruct x
| x : asm.fp |- _ => destruct x
| x : asm.reg_imm _ |- _ => destruct x
| x : asm.addr _ |- _ => destruct x
| x : asm.memop |- _ => destruct x
end; cbn [wInst]; price_registers.
Qed.
Lemma shared_ticks {a} op r (addr : asm.addr a) k f fs : block_ticks (wShareInst op r addr (k,(f,fs)))=Some 1.
Proof. destruct addr; destruct op; cbn [wShareInst]; price_registers. Qed.
Definition primitive_price {a} (p : wordLang.prog a) :=
match p with
| wordLang.Call _ _ _ _ | wordLang.Loop _ _ _ | wordLang.Seq _ _ | wordLang.If _ _ _ _ _
| wordLang.Alloc _ _ | wordLang.Install _ _ _ _ _ | wordLang.StoreConsts _ _ _ _ _
| wordLang.MustTerminate _ =>None
| wordLang.Tick | wordLang.Raise _ | wordLang.ShareInst _ _ _ =>Some 1
| _ =>Some 0 end.
Lemma primitive_translation {a} (ac : asm_config a) p b : primitive_price p=Some b ->
forall bs k f fs, exists d, direct_ticks (fst (comp ac false p bs (k,(f,fs))))=Some d /\ d<=b.
Proof.
destruct p; cbn [primitive_price]; intros H bs k f fs; try discriminate; injection H as <-;
cbn [comp]; try solve [eexists; split; [reflexivity|lia]].
all: repeat match goal with
| |- context [let '(_,_) := wReg1 ?r ?kf in _]=>destruct (wReg1 r kf) as [? ?]
| |- context [let '(_,_) := wReg2 ?r ?kf in _]=>destruct (wReg2 r kf) as [? ?]
| |- context [if ?test then _ else _]=>destruct test
| |- context [match wordLang.exp_to_addr ?e with _=>_ end] => destruct (wordLang.exp_to_addr e)
end; cbn [fst].
all: try solve [eexists; split; [reflexivity|lia]].
all: try solve [exists 0; split; [apply block_direct; first [apply inst_ticks|apply move_aux_ticks|price_registers]|lia]].
- destruct e; cbn [fst]; try solve [exists 0; split; [reflexivity|lia]].
destruct (wReg1 _ _) as [rs r]; exists 0; split; [apply block_direct,stack_load_ticks; reflexivity|lia].
- exists 0; split; [apply block_direct,stack_load_ticks; unfold SeqStackFree; destruct (_=?_); reflexivity|lia].
- exists 1; split; [apply block_direct,shared_ticks|lia].
Qed.
Theorem primitive_simulation {a c F} ac p (s : wordSem.state a (N*c) F) b :
primitive_price p=Some b -> bounded_goal b ac (p,s).
Proof.
intro P; apply compiled_block_budget; intros bs n k f fs sp bs' n' build.
destruct (primitive_translation ac p b P (bs,n) k f fs) as (d & price & B); rewrite build in price; eauto.
Qed.
End Qz20e.

Module Qz20f.
(** Quantitative counterparts of the Galette Word-to-Stack call simulations. *)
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
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.
Import Qz20d.
Section Calls.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t).
Definition call_child (ret : (option (list N * (wordLang.cutsets * (wordLang.prog a * (N*N)))))) dest args (h : (option (N * (wordLang.prog a * (N*N))))) s :=
match wordSem.get_vars args s with
| Some xs=>match wordSem.find_code dest (wordSem.add_ret_loc ret xs) (wordSem.code s) (wordSem.state_stack_size s) with
| Some (ys,(p,ss))=>match ret with
| None =>Some (p,wordSem.call_env ys ss (wordSem.dec_clock s))
| Some (_, (live,_))=>match wordSem.cut_envs live (wordSem.locals s) with
| Some envs=>Some (p,wordSem.call_env ys ss (wordSem.push_env envs h (wordSem.dec_clock s)))
| None=>None end end
| None=>None end | None=>None end.
Definition call_follow (ret : (option (list N * (wordLang.cutsets * (wordLang.prog a * (N*N)))))) (h : (option (N * (wordLang.prog a * (N*N))))) (r : option (wordSem.result a)) s :=
match ret,r with
| Some (vs,(_, (q,_))), Some (wordSem.Result _ ys)=>match wordSem.pop_env s with
| Some u=>Some (q,wordSem.set_vars vs ys u) | None=>None end
| Some _, Some (wordSem.Exception _ y)=>match h with
| Some (v,(q,_))=>Some(q,wordSem.set_var v y s)|None=>None end
| _,_=>None end.

Theorem tail_price ac dest args h s b :
(forall p st, call_child None dest args h s=Some(p,st) -> wordSem.clock s<>0 -> bounded_goal b ac (p,st)) ->
bounded_goal b ac (wordLang.Call None dest args h,s).
Proof.
intros child. goal_intro. cbn [comp] in Hcomp.
destruct (call_dest dest args (k, (f, f'))) as [q0 dest'] eqn:Ecd. injection Hcomp as <- <- <-.
wev Hev.
destruct (wordSem.get_vars args s) as [xs|] eqn:Egv; [|injection Hev as <- _; congruence].
destruct (wordSem.bad_dest_args dest args) eqn:Ebd; [injection Hev as <- _; congruence|].
destruct (wordSem.find_code dest (wordSem.add_ret_loc NONE xs) (wordSem.code s) (wordSem.state_stack_size s))
as [[args1 [prog ss]]|] eqn:Efc; [|injection Hev as <- _; congruence].
destruct (bool_decide (h = NONE)) eqn:Eh; [apply bool_decide_spec in Eh; subst h|injection Hev as <- _; congruence].
pose proof H as HS0. sr_destr HS0.
destruct (call_dest_lemma ac k f f' s t lens dest args q0 dest' xs NONE) as (t4 & E4 & H4 & HL4 & HS4 & Hfc).
{ split; [rewrite Ebd; discriminate|]. split; [exact H|]. split; [exact Ecd|exact Egv]. }
destruct (Hfc args1 prog ss Efc) as (bs0 & i0 & bs2 & i2 & fs & sp & Ecp & Hi1 & Hi2 & Hi3 & Hthe & Hfind).
cbn [wordSem.add_ret_loc] in Efc.
destruct (wfind_code_props _ _ _ _ _ _ _ Efc) as ((p & ar & Elk) & (lx & Hxs) & HLa1 & Hne).
destruct (Hcode p prog ar Elk) as (Hpac1 & Hflat1 & _).
pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLxs.
(* argument conventions *)
unfold post_alloc_conventions in Hpac. cbn [wordLang.every_var wordLang.every_stack_var call_arg_convention] in Hpac.
assert (Hargs : args = GENLIST (fun x => 2 * x) (LENGTH args)).
{ unfold is_true in Hpac. rewrite !andb_true_iff in Hpac. destruct Hpac as [_ Hp]. apply bool_decide_spec in Hp. exact Hp. }
cbn [wordLang.max_var] in Hmax. rewrite Hargs, MAX_LIST_GENLIST_evens in Hmax.
set (sac := LENGTH args1 - k).
assert (Hsac : stack_arg_count dest' (LENGTH args) k = sac).
{ unfold sac. destruct dest as [pos|]; cbn [call_dest] in Ecd.
- injection Ecd as <- <-. cbn in HLa1 |- *. rewrite HLa1, HLxs. reflexivity.
- destruct (LENGTH args =? 0) eqn:E0.
+ apply N.eqb_eq in E0. exfalso. apply (Hne eq_refl). destruct xs; [reflexivity|]. cbn in HLxs. lia.
+ apply N.eqb_neq in E0. destruct (wReg2 (LAST args) (k, (f, f'))) as [x1 r]. injection Ecd as <- <-. cbn in HLa1 |- *. lia. }
assert (HLa2 : LENGTH args1 <= LENGTH args) by (rewrite <- HLxs; destruct dest; lia).
assert (Hsf' : sac <= f') by (unfold sac; lia).
assert (Hsf : sac <= f) by (revert Hff; destruct (f' =? 0) eqn:E; [apply N.eqb_eq in E|apply N.eqb_neq in E]; lia).
unfold compile_prog in Ecp. cbv zeta in Ecp.
match type of Ecp with context [comp ?A ?B ?C ?D ?E] => destruct (comp A B C D E) as [q1 [bs3 i3]] eqn:Eq1 end.
injection Ecp as Esp Efs Ebs2 Ei2. subst sp bs2 i2.
set (svc := MAX (wordLang.max_var prog DIV 2 + 1 - k) (LENGTH args1 - k)) in *.
assert (Hsv : sac <= svc) by (unfold svc, sac, MAX; destruct (_ <? _) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia).
assert (Hfs2 : sac <= fs) by (rewrite <- Efs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
rewrite Efs in Hfind, Eq1. change (LENGTH args1 - k) with sac in Hfind.
pose proof H4 as HS4'. sr_destr HS4'.
rewrite Hsac.
pose proof (evaluate_mono _ _ _ _ E4) as [Hbm4 Hcd4]. pose proof (isPREFIX_LENGTH' _ _ Hbm4) as Hlbm4.
destruct (wordSem.clock s =? 0) eqn:Ec0.
- injection Hev as <- <-. apply N.eqb_eq in Ec0.
exists 0, (empty_env (set_stack_space (stack_space t4 + (f - sac)) t4)), (SOME TimeOut). split; [apply N.le_0_l|]. split.
{ rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_call_tail (f - sac) dest' _ t4 Hus0 ltac:(lia) Hfind).
rewrite <- Hclock0, Ec0. reflexivity. }
cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi0|congruence].
- apply N.eqb_neq in Ec0.
destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.dec_clock s))) as [res' s'] eqn:Ep.
destruct (wordSem.bad_fun_return res') eqn:Ebf; injection Hev as <- <-; [congruence|].
assert (E4c : forall ck, evaluate (q0, set_clock (clock t + ck) t) = (NONE, set_clock (clock t + ck) t4)).
{ intros ck. rewrite (evaluate_call_dest_clock _ _ _ _ _ _ _ _ _ Ecd), E4. reflexivity. }
assert (Ect : clock t = clock t4) by congruence.
destruct (stack_space t4 + (f - sac) <? fs - sac) eqn:Eov.
+ apply N.ltb_lt in Eov. exists 0. eexists. eexists. split; [apply N.le_0_l|]. split.
{ rewrite (ev_seq_none _ _ _ _ (E4c 0)).
rewrite (ev_call_tail (f - sac) dest' _ (set_clock (clock t + 0) t4) Hus0 ltac:(stk_fields; lia) Hfind).
stk_fields. replace (clock t + 0 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite ev_seq, ev_stackalloc. unfold dec_clock. stk_fields. rewrite Hus0. cbn [negb].
replace (stack_space t4 + (f - sac) <? fs - sac) with true by (symmetry; apply N.ltb_lt; lia).
reflexivity. }
rewrite bd_true' by (destruct res' as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
split; [reflexivity|]. unfold empty_env. stk_fields. split.
{ rewrite Hffi0. exact (clock.evaluate_io_events_mono _ _ _ _ Ep). }
pose proof (stack_max.evaluate_stack_limit _ _ _ _ Ep) as Hsl'. pose proof (stack_max.evaluate_stack_max _ _ _ _ Ep) as Hsm'.
unfold wordSem.call_env, wordSem.dec_clock in Hsl', Hsm'. ws_fields. rewrite Hsl'.
destruct Hssr0 as (A1 & A2 & A3). rewrite A2.
destruct (wordSem.stack_max s) as [m|] eqn:Esm.
* destruct (A3 m eq_refl) as (B1 & B2 & z & B3 & B4). rewrite B3 in Hsm'. destruct ss as [x|]; cbn in Hsm'.
-- cbn in Hthe. subst x. destruct (wordSem.stack_max s') as [y|]; cbn in Hsm' |- *; [|lia].
unfold MAX in Hsm'. destruct (m <? z + fs) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia.
-- rewrite Hsm'. cbn. lia.
* rewrite Hsm'. cbn. lia.
+ apply N.ltb_ge in Eov.
assert (Hargsl : forall n0 v, lookup n0 (fromList2 args1) = SOME v -> lookup n0 (wordSem.locals s) = SOME v).
{ intros n0 v Hl. apply (get_vars_fromList2_eq args s xs n0 v). split; [rewrite <- Hargs; exact Egv|].
apply (lookup_fromList2_prefix n0 args1 xs v). split; [apply isPREFIX_iff; exists lx; exact Hxs|exact Hl]. }
pose proof (state_rel_call_env ac k f f' fs svc s t4 lens args1 ss sac H4 Hargsl eq_refl Hsf Hsv (eq_sym Efs) Hthe Eov) as H5.
set (T5 := set_stack_space (stack_space t4 + (f - sac) - (fs - sac)) (dec_clock (set_stack_space (stack_space t4 + (f - sac)) t4))) in H5.
assert (reached : call_child None dest args None s=Some(prog,wordSem.call_env args1 ss (wordSem.dec_clock s))) by (unfold call_child; rewrite Egv; cbn [wordSem.add_ret_loc]; rewrite Efc; reflexivity).
destruct (child _ _ reached Ec0 k fs svc res' s' T5 bs0 i0 bs3 i3 q1 lens)
as (ck & t1 & res1 & B & Eq & HR).
{ split; [exact Ep|]. split; [exact Hres|]. split; [exact H5|]. split; [exact Hpac1|]. split; [exact Hflat1|].
split; [exact Eq1|]. split; [exact Hi1|]. split; [unfold T5, dec_clock; stk_fields; lia|].
split; [unfold T5, dec_clock; stk_fields; eapply isPREFIX_TRANS; split; [exact Hi3|apply isPREFIX_DROP; exact Hbm4]|].
split.
- pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. unfold T5, dec_clock. stk_fields.
apply Hgl. cbn [get_labels]. right. exact Hz.
- unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2.
unfold MAX. destruct (_ <? _) eqn:E; [apply N.ltb_lt in E|apply N.ltb_ge in E]; lia. }
exists ck, t1, res1. split; [exact B|]. split.
{ rewrite (ev_seq_none _ _ _ _ (E4c ck)).
rewrite (ev_call_tail (f - sac) dest' _ (set_clock (clock t + ck) t4) Hus0 ltac:(stk_fields; lia) Hfind).
stk_fields. replace (clock t + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite ev_seq, ev_stackalloc.
assert (ES : set_stack_space (stack_space (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) - (fs - sac))
(dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) = set_clock (clock T5 + ck) T5).
{ rewrite Ect. unfold T5, dec_clock, set_clock, set_stack_space. cbn. f_equal. lia. }
replace (use_stack (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4)))) with true by (symmetry; exact Hus0).
replace (stack_space (dec_clock (set_stack_space (stack_space t4 + (f - sac)) (set_clock (clock t + ck) t4))) <? fs - sac)
with false by (symmetry; apply N.ltb_ge; unfold dec_clock; stk_fields; lia).
cbn [negb]. rewrite ES, Eq.
destruct (decide (OPTION_MAP compile_result res' = res1)) as [<-|Hne1].
- rewrite bad_fun_return_compile_result, Ebf. reflexivity.
- rewrite bd_true' in HR by exact Hne1. destruct HR as (-> & _). reflexivity. }
destruct res' as [[]|]; cbn [wordSem.bad_fun_return] in Ebf; try discriminate Ebf; exact HR.
Qed.
End Calls.
End Qz20f.

Module Qz210.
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
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import Qz20d.
Section Sequence.
Context {a : N} {c F : Type}.
Definition sequence_grade (q : wordLang.prog a) (s : wordSem.state a (N*c) F) (first : N)
(next : wordSem.state a (N*c) F->N) :=
match wordSem.evaluate (q,s) with (None,u)=>first+next u|_=>first end.
Theorem sequence_simulation ac p q (s : wordSem.state a (N*c) F) m next_cost :
bounded_goal m ac (p,s) -> (forall u, wordSem.evaluate (p,s)=(None,u) -> bounded_goal (next_cost u) ac (q,u)) ->
bounded_goal (sequence_grade p s m next_cost) ac (wordLang.Seq p q,s).
Proof.
intros first next. goal_intro. unfold sequence_grade. rewrite wev_seq in Hev.
destruct (wordSem.evaluate (p, s)) as [res' s1'] eqn:E1.
pose proof (wordSem.evaluate_clock _ _ _ _ E1) as [Hp Ht1].
destruct (pac_seq _ _ _ Hpac) as [Hpap Hpaq]. cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hfl1 Hfl2].
cbn [wordLang.max_var] in Hmax. rewrite MAX_lt_iff in Hmax. destruct Hmax as [Hm1 Hm2].
cbn [comp] in Hcomp.
destruct (comp ac false p (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ep.
destruct (comp ac false q (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Eq.
injection Hcomp as <- <- <-.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ep) as Hp1. pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Eq) as Hp2.
cbn [FST fst] in Hp1, Hp2.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ep Hbs1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
cbn [get_labels] in Hlab.
assert (Hlab1 : get_labels q1 SUBSET loc_check (code t)) by (intros x Hx; apply Hlab; left; exact Hx).
assert (Hlab2 : get_labels q2 SUBSET loc_check (code t)) by (intros x Hx; apply Hlab; right; exact Hx).
pose proof H as HS0. sr_destr HS0.
destruct (first k f f' res' s1' t bs n bs1 n1 q1 lens) as (ck & t1 & res1 & B1 & Eq1 & HR1).
{ split; [exact E1|]. split; [destruct (bool_decide (res' = NONE)) eqn:Eb; [apply bool_decide_spec in Eb; congruence|injection Hev as <- _; exact Hres]|].
split; [exact H|]. split; [exact Hpap|]. split; [exact Hfl1|]. split; [exact Ep|].
split; [exact Hbs1|]. split; [exact Hbs2|]. split; [eapply isPREFIX_TRANS; split; eassumption|].
split; [exact Hlab1|exact Hm1]. }
destruct (bool_decide (res' = NONE)) eqn:Eb.
- apply bool_decide_spec in Eb. subst res'.
destruct (decide (res1 = NONE)) as [->|Hr1].
+ cbn [option_map] in HR1. rewrite bd_neq_false in HR1.
pose proof (stack_swap.evaluate_stack_swap p s) as Hsw. rewrite E1 in Hsw. destruct Hsw as (_ & Hhnd & _).
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbm Hcd]. stk_fields.
pose proof HR1 as HS1. sr_destr HS1.
destruct (next s1' eq_refl k f f' res s1 t1 bs1 n1 bs2 n2 q2 lens) as (ck' & t2 & res2 & B2 & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HR1|]. split; [exact Hpaq|]. split; [exact Hfl2|].
split; [exact Eq|]. split; [exact HL1|].
pose proof (isPREFIX_LENGTH' _ _ Hbm) as Hlbm.
split; [lia|]. split.
- rewrite <- HE1. eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP. exact Hbm.
- split; [|exact Hm2]. intros x Hx. apply (loc_check_SUBSET _ _ Hcd), Hlab2, Hx. }
exists (ck + ck'), t2, res2. split; [lia|]. split.
{ rewrite ev_seq. rewrite N.add_assoc.
assert (Hnt : (NONE : option (stackSem.result a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' q1 (set_clock (clock t + ck) t) NONE t1 (conj Eq1 Hnt)) as Ea.
stk_fields. rewrite set_clock_set_clock in Ea. rewrite Ea. exact Eq2. }
rewrite Hhnd in HR2. exact HR2.
+ destruct (bool_decide (OPTION_MAP compile_result NONE <> res1)) eqn:Ec;
[|apply bdf in Ec; exfalso; apply Ec; cbn [option_map]; intros E; apply Hr1; symmetry; exact E].
destruct HR1 as (-> & Hio & Hslim).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [lia|]. split; [rewrite ev_seq, Eq1; reflexivity|].
rewrite bd_true' by (destruct res as [r|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r Hgd), E|discriminate]).
split; [reflexivity|]. split.
* eapply isPREFIX_TRANS; split; [exact Hio|]. eapply clock.evaluate_io_events_mono; exact Hev.
* eapply stack_max.evaluate_stack_limit_stack_max; split; eassumption.
- injection Hev as <- <-. exists ck, t1, res1. split; [destruct res'; cbn [option_map] in *; try lia; discriminate|]. split; [|exact HR1].
rewrite ev_seq, Eq1. destruct res1 as [r1|]; [reflexivity|].
exfalso. apply bdf in Eb.
destruct (bool_decide (OPTION_MAP compile_result res' <> NONE)) eqn:Ec.
+ destruct HR1 as [HH1 _]. discriminate.
+ apply bdf in Ec. apply Ec. destruct res'; [discriminate|congruence].
Qed.
End Sequence.
Section Branch.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t) (t : stackSem.state a c ffi_t).
Lemma priced_branch left right ac c1 c2 s k f f' lens (T : stackSem.state a c ffi_t) bs n bs1 n1 bs2 n2 q1 q2 (b : bool) res s1 :
bounded_goal left ac (c1, s) -> bounded_goal right ac (c2, s) ->
wordSem.evaluate (if b then c1 else c2, s) = (res, s1) -> res <> SOME wordSem.Error ->
state_rel ac k f f' s T lens 0 ->
is_true (post_alloc_conventions k c1) -> is_true (post_alloc_conventions k c2) ->
is_true (flat_exp_conventions c1) -> is_true (flat_exp_conventions c2) ->
comp ac false c1 (bs, n) (k, (f, f')) = (q1, (bs1, n1)) ->
comp ac false c2 (bs1, n1) (k, (f, f')) = (q2, (bs2, n2)) ->
LENGTH (append bs) <= n -> n - LENGTH (append bs) <= LENGTH (bitmaps T) ->
is_true (isPREFIX (append bs2) (DROP (n - LENGTH (append bs)) (bitmaps T))) ->
get_labels q1 SUBSET loc_check (code T) -> get_labels q2 SUBSET loc_check (code T) ->
wordLang.max_var c1 < 2 * f' + 2 * k -> wordLang.max_var c2 < 2 * f' + 2 * k ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=(if b then left else right) /\ evaluate (if b then q1 else q2, set_clock (clock T + ck) T) = (res1, t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Proof.
intros IH1 IH2 Hev Hres H Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hb1 Hb2 Hpre Hl1 Hl2 Hm1 Hm2.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp. cbn [FST fst] in Hp.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec1 Hb1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
destruct b.
- apply (IH1 k f f' res s1 T bs n bs1 n1 q1 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp1|]. split; [exact Hf1|].
split; [exact Ec1|]. split; [exact Hb1|]. split; [exact Hb2|].
split; [eapply isPREFIX_TRANS; split; eassumption|]. split; [exact Hl1|exact Hm1].
- apply (IH2 k f f' res s1 T bs1 n1 bs2 n2 q2 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp2|]. split; [exact Hf2|].
split; [exact Ec2|]. split; [exact HL1|]. split; [lia|].
split; [rewrite <- HE1; exact Hpre|]. split; [exact Hl2|exact Hm2].
Qed.


Definition branch_grade cmp r ri s (left right : N) :=
match wordSem.get_var r s,wordSem.get_var_imm ri s with
| Some x,Some y=>match wordSem.word_cmp cmp x y with Some true=>left|Some false=>right|None=>0 end
| _,_=>0 end.
Lemma branch_simulation ac cmp r1 ri c1 c2 s left right :
bounded_goal left ac (c1,s) -> bounded_goal right ac (c2,s) ->
bounded_goal (branch_grade cmp r1 ri s left right) ac (wordLang.If cmp r1 ri c1 c2,s).
Proof.
intros IH1 IH2. goal_intro. unfold branch_grade.
wev Hev.
destruct (wordSem.get_var r1 s) as [x|] eqn:Ex; [|injection Hev as <- _; congruence].
destruct (wordSem.get_var_imm ri s) as [y|] eqn:Ey; [|injection Hev as <- _; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Ecmp; [|injection Hev as <- _; congruence].
assert (Hevb : wordSem.evaluate (if b then c1 else c2, s) = (res, s1)) by (destruct b; exact Hev).
destruct (pac_if _ _ _ _ _ _ Hpac) as (He1 & Hei & Hp1 & Hp2).
cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hf1 Hf2].
cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (Hmr & Hm1 & Hm2).
cbn [comp] in Hcomp.
destruct (wReg1 r1 (k, (f, f'))) as [x1 r'] eqn:Ew1.
destruct (comp ac false c1 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec1.
destruct (comp ac false c2 (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
assert (Hlab' : forall X : prog a, get_labels X SUBSET loc_check (code t) ->
forall t', is_true (sptree.subspt (code t) (code t')) -> get_labels X SUBSET loc_check (code t'))
by (intros X HX t' Hs z Hz; apply (loc_check_SUBSET _ _ Hs), HX, Hz).
destruct ri as [r|imm].
- destruct (wReg2 r (k, (f, f'))) as [x2 nn] eqn:Ew2. injection Hcomp as <- <- <-.
cbn [wordSem.get_var_imm] in Ey.
destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
destruct (evaluate_wStackLoad_wReg2 ac k f f' r x2 nn s T1 lens y) as (T2 & E2 & Hc2 & HB2 & HT2 & HL2 & HS2 & HR2 & _ & G2);
[split; [exact Ew2|]; split; [apply Hei; reflexivity|]; split; [exact Ey|exact HT1]|].
rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1]. pose proof (evaluate_mono _ _ _ _ E2) as [_ Hcd2].
edestruct (priced_branch left right ac c1 c2 s k f f' lens T2 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT2 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
+ rewrite <- HB2, HB1. exact Hbs2.
+ rewrite <- HB2, HB1. exact Hpre.
+ apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
+ apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
+ exact Hm1.
+ exact Hm2.
+ exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite wStackLoad_append, (load_clock _ _ _ _ _ E1), (load_clock _ _ _ _ _ E2), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite (HR2 r' Hr'k), G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
rewrite G2, Ecmp. rewrite Hc1, Hc2 in *. destruct b; exact Eq.
- cbn [wordSem.get_var_imm] in Ey. injection Ey as <-.
destruct (valid_imm ac (inr cmp) imm) eqn:Ev; injection Hcomp as <- <- <-.
+ destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
edestruct (priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1. exact Hbs2.
* rewrite HB1. exact Hpre.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). exact Hcd1.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). exact Hcd1.
* exact Hm1.
* exact Hm2.
* exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite (load_clock _ _ _ _ _ E1), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm].
rewrite Ecmp. rewrite Hc1 in *. destruct b; exact Eq.
+ cbn [fst] in *.
destruct (evaluate_const_inst ac k f f' s t lens 0 imm H) as (T0 & E0 & Hc0 & HT0 & HL0 & HS0' & G0).
destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s T0 lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact HT0]|].
cbn [get_labels] in Hlab. rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E0) as [HB0 Hcd0]. pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
assert (HB0' : bitmaps T0 = bitmaps t) by (rewrite ev_inst, inst_const in E0; injection E0 as <-; reflexivity).
edestruct (priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 IH1 IH2 Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1, HB0'. exact Hbs2.
* rewrite HB1, HB0'. exact Hpre.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_introl Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_intror Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
* exact Hm1.
* exact Hm2.
* exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite ev_seq, evaluate_const_inst_clock, E0. cbn [PAIR_MAP I FST SND fst snd].
rewrite (load_clock _ _ _ _ _ E1), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
pose proof (HR1 (k + 1) ltac:(lia)) as G0'. unfold stackSem.get_var in G0'. rewrite G0', G0.
rewrite Ecmp. rewrite Hc0, Hc1 in *. destruct b; exact Eq.
Qed.

End Branch.

Section Loop.
Context {a : N} {c F : Type}.
Implicit Types (s : wordSem.state a (N*c) F).
Definition loop_step_grade names p s (body again : wordSem.state a (N*c) F -> N) :=
match wordSem.cut_state (names,LN) s with
| None=>0
| Some x=>let '(r,u):=wordSem.evaluate (p,x) in
body x + if wordSem.cont_loop r then if wordSem.clock u=?0 then 0 else again (wordSem.dec_clock u) else 0 end.
Lemma loop_step ac names c0 en s body again :
(forall x, wordSem.cut_state (names,LN) s=Some x -> bounded_goal (body x) ac (c0,x)) ->
(forall x q r, wordSem.cut_state (names,LN) s=Some x -> wordSem.evaluate (c0,x)=(q,r) ->
wordSem.cont_loop q=true -> wordSem.clock r<>0 -> bounded_goal (again (wordSem.dec_clock r)) ac (wordLang.Loop names c0 en,wordSem.dec_clock r)) ->
bounded_goal (loop_step_grade names c0 s body again) ac (wordLang.Loop names c0 en,s).
Proof.
intros body_ok again_ok. goal_intro. unfold loop_step_grade. pose proof Hcomp as Hcomp0. cbn [comp] in Hcomp.
destruct (comp ac false c0 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec. injection Hcomp as <- <- <-.
pose proof Hev as Hev0. rewrite wev_loop in Hev.
destruct (wordSem.cut_state (names, LN) s) as [x|] eqn:Ecut; [|injection Hev as <- _; congruence].
destruct (wcut_state_fields _ _ _ Ecut) as (Xc & Xt & Xh & Xf & Xsl & Xsm).
destruct (wordSem.evaluate (c0, x)) as [q r] eqn:Eb.
destruct (wordSem.evaluate_clock _ _ _ _ Eb) as [Rc Rt].
pose proof (state_rel_cut_state _ _ _ _ _ _ _ _ _ (conj H Ecut)) as Hx.
pose proof (pac_loop _ _ _ _ Hpac) as Hpac1. cbn [flat_exp_conventions] in Hflat.
pose proof Hmax as Hmax0. cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (_ & Hm1 & _).
cbn [get_labels] in Hlab.
pose proof H as HS0. sr_destr HS0.
assert (Hq : q <> SOME wordSem.Error).
{ intros ->. cbn [wordSem.cont_loop] in Hev. rewrite bool_decide_eq_false_2 in Hev by discriminate.
injection Hev as <- _. congruence. }
destruct (body_ok x eq_refl k f f' q r t bs n bs1 n1 q1 lens) as (ck & t1 & res1 & B1 & Eq1 & HR1).
{ split; [exact Eb|]. split; [exact Hq|]. split; [exact Hx|]. split; [exact Hpac1|]. split; [exact Hflat|].
split; [exact Ec|]. split; [exact Hbs1|]. split; [exact Hbs2|]. split; [exact Hpre|]. split; [exact Hlab|exact Hm1]. }
destruct (decide (OPTION_MAP compile_result q = res1)) as [<-|Hne].
2:{
rewrite bd_true' in HR1 by exact Hne. destruct HR1 as (-> & Hio & Hslim).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [apply (N.le_trans _ _ _ B1),N.le_add_r|]. split; [rewrite ev_loop, Eq1; reflexivity|].
rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
split; [reflexivity|].
assert (Hfin : isPREFIX (io_events (wordSem.ffi r)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1).
{ destruct (wordSem.cont_loop q).
- destruct (wordSem.clock r =? 0).
+ injection Hev as <- <-. unfold wordSem.flush_state. ws_fields. split; [apply isPREFIX_REFL|exact Hslim].
+ split; [exact (clock.evaluate_io_events_mono _ _ _ _ Hev)|].
exact (stack_max.evaluate_stack_limit_stack_max _ _ _ _ (conj Hev Hslim)).
- destruct (bool_decide (q = SOME (wordSem.Break 0))).
+ destruct (wordSem.cut_state (en, LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-.
* destruct (wcut_state_fields _ _ _ Ec2) as (_ & _ & _ & -> & -> & ->). split; [apply isPREFIX_REFL|exact Hslim].
* congruence.
+ injection Hev as <- <-. split; [apply isPREFIX_REFL|exact Hslim]. }
destruct Hfin as [Hio2 Hsl2]. split; [eapply isPREFIX_TRANS; split; eassumption|exact Hsl2]. }
rewrite bd_neq_false in HR1. rewrite Xh in HR1.
pose proof (cont_loop_compile_result q) as Hclc.
destruct (wordSem.cont_loop q) eqn:Ecl.
- assert (HRr : state_rel ac k f f' r t1 lens 0 /\ OPTION_MAP compile_result q <> SOME TimeOut).
{ destruct q as [rq|]; [destruct rq|]; cbn [wordSem.cont_loop] in Ecl; try discriminate Ecl;
(split; [exact HR1|discriminate]). }
destruct HRr as [HRr HnT]. pose proof HRr as HS1. sr_destr HS1.
destruct (wordSem.clock r =? 0) eqn:Erc.
+ injection Hev as <- <-. exists ck, (empty_env t1), (SOME TimeOut). split; [lia|]. split.
{ rewrite ev_loop, Eq1, Hclc, <- Hclock0, Erc. reflexivity. }
cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env. ws_fields. stk_fields. split; [symmetry; exact Hffi0|exact Hclock0].
+ apply N.eqb_neq in Erc.
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbm Hcd]. stk_fields.
pose proof (isPREFIX_LENGTH' _ _ Hbm) as Hlbm.
destruct (again_ok x q r eq_refl Eb Ecl Erc k f f' res s1 (dec_clock t1) bs n bs1 n1 (Loop q1) lens) as (ck' & t2 & res2 & B2 & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [apply state_rel_dec_clock; exact HRr|].
split; [exact Hpac|]. split; [exact Hflat|]. split; [exact Hcomp0|]. split; [exact Hbs1|].
unfold dec_clock. stk_fields. split; [lia|].
split; [eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm]|].
split; [intros z Hz; apply (loc_check_SUBSET _ _ Hcd), Hlab, Hz|exact Hmax0]. }
exists (ck + ck'), t2, res2. split; [lia|]. split.
{ rewrite ev_loop, N.add_assoc.
pose proof (evaluate_add_clock ck' q1 (set_clock (clock t + ck) t) _ t1 (conj Eq1 HnT)) as Ea.
stk_fields. rewrite set_clock_set_clock in Ea. rewrite Ea, Hclc. stk_fields.
replace (clock t1 + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_set_clock_add by lia. exact Eq2. }
assert (Hh2 : wordSem.handler (wordSem.dec_clock r) = wordSem.handler s).
{ unfold wordSem.dec_clock. ws_fields. rewrite (evaluate_cont_loop_handler _ _ _ _ (conj Eb Ecl)). exact Xh. }
rewrite Hh2 in HR2. exact HR2.
- destruct (bool_decide (q = SOME (wordSem.Break 0))) eqn:Ebk.
+ apply bool_decide_spec in Ebk. subst q.
destruct (wordSem.cut_state (en, LN) r) as [s2|] eqn:Ec2; injection Hev as <- <-; [|congruence].
exists ck, t1, NONE. split; [lia|]. split; [rewrite ev_loop, Eq1; reflexivity|].
cbn [option_map]. rewrite bd_neq_false. eapply state_rel_cut_state; split; [exact HR1|exact Ec2].
+ apply bdf in Ebk. injection Hev as <- <-.
exists ck, t1, (exit_loop (OPTION_MAP compile_result q)). split; [lia|]. split; [rewrite ev_loop, Eq1, Hclc; reflexivity|].
rewrite <- (exit_loop_compile_result q Ebk), bd_neq_false.
destruct q as [rq|]; [destruct rq|]; cbn [wordSem.exit_loop]; try exact HR1; discriminate Ecl.
Qed.

End Loop.
End Qz210.

Module Qz211.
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
Import Qz20e Qz20f Qz210.
Section Segments.
Context {a : N}.
Definition combine (f:N->N->N) l r :=
match l,r with Some x,Some y=>Some (f x y)|_,_=>None end.
Fixpoint segment_price (p : wordLang.prog a) :=
match p with
| wordLang.Seq l r =>combine N.add (segment_price l) (segment_price r)
| wordLang.If _ _ _ l r=>combine N.max (segment_price l) (segment_price r)
| wordLang.Loop _ body _=>segment_price body
| wordLang.Call None _ _ None=>Some 0
| wordLang.Call None _ _ (Some _)=>None
| wordLang.Call (Some (_,(_, (ret,_)))) _ _ h=>combine N.max (segment_price ret)
(match h with Some (_, (q,_))=>segment_price q|None=>Some 0 end)
| _=>primitive_price p end.
Definition program_rate (ds : list (N*(N*wordLang.prog a))) :=
List.fold_right (fun f acc=>combine N.max (segment_price (snd(snd f))) acc) (Some 0) ds.
Definition priced_code (code0 : num_map (N*wordLang.prog a)) rate := forall idx ns p, lookup idx code0=Some(ns,p) ->
exists b, segment_price p=Some b /\ b<=rate.
Lemma program_rate_sound ds rate : program_rate ds=Some rate -> priced_code (fromAList ds) rate.
Proof.
intros computed idx ns p L. rewrite lookup_fromAList in L; apply ALOOKUP_In in L.
induction ds as [|[i [m q]] ds IH] in rate,computed,L|-*; [contradiction|].
change (combine N.max (segment_price q) (program_rate ds)=Some rate) in computed.
destruct (segment_price q) as [x|] eqn:X,(program_rate ds) as [y|] eqn:Y; try discriminate computed.
injection computed as <-. destruct L as [E|L].
- injection E as _ _ <-; eexists; split; [exact X|lia].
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
- eapply IH; exact B.
Qed.
End Segments.
End Qz211.

Module Qz212.
Import Base.
Import Qz211.

Open Scope N_scope.
Example allocated_segment_rate : program_rate WordPipeline.optimized = Some 308.
Proof. vm_compute. reflexivity. Qed.
End Qz212.

Module Qz213.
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
Import Qz20d Qz211 Qz210.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import code.
Section Amortized.
Context {a:N} {c F:Type}.
Implicit Types (p q:wordLang.prog a) (s:wordSem.state a (N*c) F).
Definition budget rate base p s := base + rate * (wordSem.clock s - wordSem.clock (snd (wordSem.evaluate (p,s)))).
Lemma widen b d ac p s : b<=d -> bounded_goal b ac (p,s) -> bounded_goal d ac (p,s).
Proof.
intros le sim k f fs r u t bs n bs' n' sp ls pre.
destruct (sim _ _ _ _ _ _ _ _ _ _ _ _ pre) as (ck & v & z & bound & run).
exists ck,v,z; split; [lia|exact run].
Qed.
Lemma priced_code_preserved R b p s r u : priced_code (wordSem.code s) R ->
segment_price p=Some b -> wordSem.evaluate (p,s)=(r,u) -> wordSem.code u=wordSem.code s.
Proof.
intros table price run. symmetry. eapply no_install_evaluate_const_code; split; [exact run|].
split; [eapply priced_no_install; exact price|]. intros i n q found.
destruct (table i n q found) as [d [D _]]; eapply priced_no_install; exact D.
Qed.
Lemma budget_sequence R b d ac p q s :
bounded_goal (budget R b p s) ac (p,s) ->
(forall u, wordSem.evaluate (p,s)=(None,u) -> bounded_goal (budget R d q u) ac (q,u)) ->
bounded_goal (budget R (b+d) (wordLang.Seq p q) s) ac (wordLang.Seq p q,s).
Proof.
intros first next. eapply widen; [|exact (sequence_simulation ac p q s _ (budget R d q) first next)].
unfold sequence_grade,budget. rewrite wev_seq. destruct (wordSem.evaluate (p,s)) as [r u] eqn:E.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as le1.
destruct r as [r|]; cbn [snd].
- rewrite bool_decide_eq_false_2 by discriminate; cbn [snd]; lia.
- rewrite bool_decide_eq_true_2 by reflexivity.
destruct (wordSem.evaluate (q,u)) as [z v] eqn:D. cbn [snd].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ D)) as le2.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma budget_branch R b d ac cmp r ri p q s :
bounded_goal (budget R b p s) ac (p,s) -> bounded_goal (budget R d q s) ac (q,s) ->
bounded_goal (budget R (N.max b d) (wordLang.If cmp r ri p q) s) ac (wordLang.If cmp r ri p q,s).
Proof.
intros P Q. eapply widen; [|exact (branch_simulation ac cmp r ri p q s _ _ P Q)].
unfold branch_grade,budget. rewrite (wordSem.evaluate_eqn (wordLang.If cmp r ri p q) s).
cbn [wordSem.evaluate_body]. destruct (wordSem.get_var r s) as [x|]; [|apply N.le_0_l].
destruct (wordSem.get_var_imm ri s) as [y|]; [|apply N.le_0_l].
destruct (wordSem.word_cmp cmp x y) as [[|]|]; [apply N.add_le_mono_r,N.le_max_l|apply N.add_le_mono_r,N.le_max_r|apply N.le_0_l].
Qed.
Lemma budget_loop R b ac names p en s : b<=R ->
(forall x, wordSem.cut_state (names,LN) s=Some x -> bounded_goal (budget R b p x) ac (p,x)) ->
(forall x r u, wordSem.cut_state (names,LN) s=Some x -> wordSem.evaluate (p,x)=(r,u) ->
wordSem.cont_loop r=true -> wordSem.clock u<>0 -> bounded_goal (budget R b (wordLang.Loop names p en) (wordSem.dec_clock u))
ac (wordLang.Loop names p en,wordSem.dec_clock u)) ->
bounded_goal (budget R b (wordLang.Loop names p en) s) ac (wordLang.Loop names p en,s).
Proof.
intros cap body again.
eapply widen; [|exact (loop_step ac names p en s (budget R b p) (budget R b (wordLang.Loop names p en)) body again)].
unfold loop_step_grade,budget. rewrite (wev_loop names p en s).
destruct (wordSem.cut_state (names,LN) s) as [x|] eqn:X; [|apply N.le_0_l].
pose proof (proj1 (wcut_state_fields _ _ _ X)) as Xc. rewrite Xc.
destruct (wordSem.evaluate (p,x)) as [r u] eqn:U. cbn [snd].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ U)) as Uc. rewrite Xc in Uc.
destruct (wordSem.cont_loop r).
- destruct (wordSem.clock u=?0) eqn:H.
+ unfold wordSem.flush_state; cbn [snd]; ws_fields; rewrite N.add_0_r; reflexivity.
+ apply N.eqb_neq in H.
destruct (wordSem.evaluate (wordLang.Loop names p en,wordSem.dec_clock u)) as [z v] eqn:V. cbn [snd].
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ V)) as Vc.
unfold wordSem.dec_clock in Vc |- *; ws_fields.
replace (wordSem.clock s-wordSem.clock v) with
((wordSem.clock s-wordSem.clock u)+1+((wordSem.clock u-1)-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
- rewrite N.add_0_r. destruct (bool_decide (r=Some (wordSem.Break 0))); [|reflexivity].
destruct (wordSem.cut_state (en,LN) u) as [v|] eqn:V; [|reflexivity].
cbn [snd]. rewrite (proj1 (wcut_state_fields _ _ _ V)); reflexivity.
Qed.
End Amortized.
End Qz213.

Module Qz214.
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
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_call.
Import Qz20d Qz20f.
Section Returning.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t).
Lemma returning_price ac vs live ret_code l1 l2 dest args h s bc kc :
let ret := Some (vs,(live,(ret_code,(l1,l2)))) in
(forall p st, call_child ret dest args h s=Some (p,st) -> wordSem.clock s<>0 -> bounded_goal bc ac (p,st)) ->
(forall p st r u q y, call_child ret dest args h s=Some (p,st) -> wordSem.clock s<>0 ->
wordSem.evaluate (p,st)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal kc ac (q,y)) ->
bounded_goal (bc+kc) ac (wordLang.Call ret dest args h,s).
Proof.
cbv zeta. intros child follow. goal_intro. cbn [comp] in Hcomp.
destruct (call_dest dest args (k, (f, f'))) as [q0 dest'] eqn:Ecd.
destruct (wLive live (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ewl.
destruct (comp ac false ret_code (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
pose proof (call_ret_convs k f' vs live ret_code l1 l2 dest args h Hpac Hflat Hmax)
as (Hargs & Hvs & Hpac2 & Hflat2 & Hmax2 & Hlive & Hla & Hlv & Hhcl).
wev Hev.
destruct (wordSem.get_vars args s) as [xs|] eqn:Egv; [|injection Hev as <- _; congruence].
destruct (wordSem.bad_dest_args dest args) eqn:Ebd; [injection Hev as <- _; congruence|].
cbn [wordSem.add_ret_loc] in Hev.
destruct (wordSem.find_code dest (Loc l1 l2 :: xs) (wordSem.code s) (wordSem.state_stack_size s))
as [[args1 [prog ss]]|] eqn:Efc; [|injection Hev as <- _; congruence].
destruct (⌜domain (FST live) = {}⌝ || negb (ALL_DISTINCT vs)) eqn:Elv; [injection Hev as <- _; congruence|].
apply orb_false_iff in Elv as [Elv _].
destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|] eqn:Ecut; [|injection Hev as <- _; congruence].
pose proof H as HS0. sr_destr HS0.
assert (Hf'0 : f' <> 0).
{ destruct (domain_nonempty _ Elv) as [x Hx]. destruct (Hlive x (or_introl Hx)) as (_ & Hx1 & Hx2).
intros ->. assert (x DIV 2 < k) by (apply N.Div0.div_lt_upper_bound; lia). lia. }
assert (Hf : f = f' + 1) by (revert Hff; rewrite (proj2 (N.eqb_neq f' 0) Hf'0); auto).
destruct (call_dest_lemma ac k f f' s t lens dest args q0 dest' xs (SOME (vs, (live, (ret_code, (l1, l2))))))
as (t4 & E4 & H4 & HL4 & HS4 & Hfc).
{ split; [rewrite Ebd; discriminate|]. split; [exact H|]. split; [exact Ecd|exact Egv]. }
destruct (Hfc args1 prog ss Efc) as (bs0 & i0 & bs3 & i3 & fs & sp & Ecp & Hi1 & Hi2 & Hi3 & Hthe & Hfind).
destruct (wfind_code_props _ _ _ _ _ _ _ Efc) as ((p & ar & Elk) & (lx & Hxs) & HLa1 & Hne).
destruct (Hcode p prog ar Elk) as (Hpac1 & Hflat1 & _).
pose proof (dec_clock.get_vars_length_lemma _ _ _ Egv) as HLxs.
pose proof (evaluate_mono _ _ _ _ E4) as [Hbm4 Hcd4]. pose proof (isPREFIX_LENGTH' _ _ Hbm4) as Hlbm4.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp2. cbn [FST fst] in Hp2.
destruct (wLive_LENGTH live (bs, n) (k, (f, f')) q1 (bs1, n1)) as [HLw1 HLw2]; [split; [exact Ewl|exact Hbs1]|].
cbn [FST SND fst snd] in HLw1, HLw2.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec2 HLw1)) as [HLc1 HLc2]. cbn [FST SND fst snd] in HLc1, HLc2.
(* the callee *)
unfold compile_prog in Ecp. cbv zeta in Ecp.
match type of Ecp with context [comp ?A ?B ?C ?D ?E] => destruct (comp A B C D E) as [qb [bs4 i4]] eqn:Eqb end.
injection Ecp as Esp Efs Ebs3 Ei3. subst sp bs3 i3.
set (sac := LENGTH args1 - k) in *.
set (svc := MAX (wordLang.max_var prog DIV 2 + 1 - k) sac) in *.
rewrite Efs in Hfind, Eqb.
assert (Hsv : sac <= svc) by (unfold svc; rewrite MAX_max; lia).
assert (Hfs2 : sac <= fs) by (rewrite <- Efs; destruct (svc =? 0) eqn:E; [apply N.eqb_eq in E|]; lia).
assert (Hsac : stack_arg_count dest' (LENGTH args + 1) k = sac).
{ unfold sac. destruct dest as [pos|]; cbn [call_dest] in Ecd.
- injection Ecd as <- <-. cbn in HLa1 |- *. lia.
- destruct (LENGTH args =? 0) eqn:E0.
+ apply N.eqb_eq in E0. injection Ecd as <- <-. cbn in HLa1 |- *. lia.
+ destruct (wReg2 (LAST args) (k, (f, f'))) as [x1 r]. injection Ecd as <- <-. cbn in HLa1 |- *.
lia. }
assert (HLa2 : LENGTH args1 <= LENGTH args + 1) by (destruct dest; cbn in HLa1; lia).
assert (HsF : sac <= f) by (unfold sac; lia).
assert (Hdr : forall r, dest' = inr r -> r <> 0 /\ r <> k).
{ intros r Er. destruct dest as [pos|]; cbn [call_dest] in Ecd; [injection Ecd as _ <-; discriminate|].
destruct (LENGTH args =? 0) eqn:E0; [injection Ecd as _ <-; discriminate|]. apply N.eqb_neq in E0.
unfold wReg2 in Ecd. destruct (LAST args DIV 2 <? k) eqn:Ek; injection Ecd as _ <-; injection Er as <-; [|lia].
apply N.ltb_lt in Ek. split; [|lia].
rewrite Hargs in Ek |- *. destruct (LAST_GENLIST_evens (LENGTH args) E0) as [Hl0 Hle].
pose proof (even_div2 _ Hle). lia. }
assert (Hnt : (NONE : option (stackSem.result a)) <> SOME TimeOut) by discriminate.
rewrite wordSem.fix_clock_evaluate in Hev.
destruct h as [[hv [hc [h1 h2]]]|].
1:{
destruct (comp ac false hc (bs2, n2) (k, (f, f'))) as [q4 [bs3 n3]] eqn:Ec4.
injection Hcomp as <- <- <-.
destruct Hhcl as (-> & Hpac4 & Hflat4 & Hmax4).
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec4) as Hp4. cbn [FST fst] in Hp4.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec4 HLc1)) as [HLd1 HLd2]. cbn [FST SND fst snd] in HLd1, HLd2.
destruct (evaluate_wLive ac k f f' lens live bs n q1 bs1 n1 s t4 envs) as (t5 & E5 & HP5 & H5 & HL5 & HS5 & HG5).
{ split; [exact Ewl|]. split; [intros x Hx; destruct (Hlive x (or_introl Hx)) as (? & ? & _); split; assumption|].
split; [intros x Hx; destruct (Hlive x (or_intror Hx)) as (? & ? & _); split; assumption|].
split; [exact H4|]. split; [lia|]. split; [exact Ecut|]. split; [exact Hbs1|]. split; [lia|].
eapply isPREFIX_TRANS; split; [exact Hp2|]. eapply isPREFIX_TRANS; split; [exact Hp4|].
eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP; exact Hbm4. }
pose proof H5 as H5'. sr_destr H5'.
pose proof (evaluate_mono _ _ _ _ E5) as [Hbm5 Hcd5]. pose proof (isPREFIX_LENGTH' _ _ Hbm5) as Hlbm5.
cbn [StackHandlerArgs StackArgs handler_slots]. rewrite Hsac.
(* space for the handler *)
destruct (stack_space t5 <? 3) eqn:Eov1.
{ apply N.ltb_lt in Eov1. exists 0, (empty_env t5), (SOME (Halt (Word (n2w 2)))). split; [apply N.le_0_l|]. split.
- rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), ev_seq, ev_seq, ev_stackalloc, Hus0.
cbn [negb]. rewrite (proj2 (N.ltb_lt _ _) Eov1). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs (SOME (2, (hc, (h1, h2)))) args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
unfold empty_env. stk_fields. exact Hffi0. }
apply N.ltb_ge in Eov1.
assert (Hlc : loc_check (code t5) (h1, h2)).
{ apply (loc_check_SUBSET _ _ (subspt_trans _ _ _ (conj Hcd4 Hcd5))), Hlab. cbn [get_labels].
cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY]. tauto. }
destruct (evaluate_PushHandler ac k f f' s t5 lens envs 2 hc h1 h2) as (tp & Ep' & Etp & HELp & HGp & HSp & HLp & HPp).
{ split; [exact Eov1|]. split; [exact HP5|exact Hlc]. }
assert (Htp : clock tp = clock t5 /\ code tp = code t5 /\ bitmaps tp = bitmaps t5 /\ use_stack tp = use_stack t5 /\ ffi tp = ffi t5).
{ rewrite Etp. stk_fields. repeat split. }
destruct Htp as (Hctp & Hcodetp & Hbmtp & Hustp & Hffitp).
destruct (stack_space tp <? sac) eqn:Eov2.
{ apply N.ltb_lt in Eov2. exists 0, (empty_env tp), (SOME (Halt (Word (n2w 2)))). split; [apply N.le_0_l|]. split.
- rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), (ev_seq_none _ _ _ _ Ep'), ev_seq.
rewrite (ev_stackargs _ _ _ _ ltac:(rewrite Hustp; exact Hus0)).
rewrite (proj2 (N.ltb_lt _ _) Eov2). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs (SOME (2, (hc, (h1, h2)))) args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
unfold empty_env. stk_fields. rewrite Hffitp. exact Hffi0. }
apply N.ltb_ge in Eov2.
assert (Hustp' : use_stack tp) by (rewrite Hustp; exact Hus0).
destruct (evaluate_stack_move k sac 0 (set_stack_space (stack_space tp - sac) tp) (f + 3))
as (T7 & E7 & S7 & R7 & ET7 & HG7 & HL7 & HS7 & HD7 & HEL7).
{ stk_fields. split; [exact Hustp'|]. split; [lia|lia]. }
cbv zeta in HEL7. stk_fields. subst T7.
set (T7 := set_regs R7 (set_stack S7 (set_stack_space (stack_space tp - sac) tp))) in *.
assert (E7' : evaluate (stack_move sac 0 (f + 3) k (StackAlloc sac), tp) = (NONE, T7))
by (rewrite (ev_stackargs _ _ _ _ Hustp'), (proj2 (N.ltb_ge _ _) Eov2); exact E7).
assert (HR7 : forall i, i <> k -> FLOOKUP R7 i = FLOOKUP (regs tp) i).
{ intros i Hi. pose proof (HG7 i Hi) as G. unfold stackSem.get_var, T7 in G. stk_fields. exact G. }
assert (Hfind7 : find_code dest' (regs T7 \\ 0) (code T7) = SOME (Seq (StackAlloc (fs - sac)) qb)).
{ apply (find_code_preserve dest' (regs t4) _ (code t4)); [exact Hfind|unfold T7; stk_fields; rewrite Hcodetp; exact Hcd5|].
intros r Er. destruct (Hdr r Er) as [Hr0 Hrk]. unfold T7. stk_fields. rewrite DOMSUB_FLOOKUP_THM.
rewrite decide_False by congruence. rewrite HR7 by exact Hrk.
pose proof (HGp r Hrk) as G. unfold stackSem.get_var in G. rewrite G.
pose proof (HG5 r Hrk) as G2. unfold stackSem.get_var in G2. exact G2. }
assert (Hc7 : clock T7 = wordSem.clock s) by (unfold T7; stk_fields; congruence).
set (CALL := Call (SOME (Seq Skip (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)), (0, (l1, l2)))) dest' (SOME (q4, (h1, h2)))).
assert (Epre : forall ck, evaluate (Seq q0 (Seq q1 (Seq (PushHandler false h1 h2 (k, (f, f'))) (Seq (stack_move sac 0 (f + 3) k (StackAlloc sac))
(Seq Skip CALL)))), set_clock (clock t + ck) t) =
evaluate (CALL, set_clock (clock T7 + ck) T7)).
{ intros ck. rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E4 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E5 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj Ep' Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E7' Hnt))).
rewrite (ev_seq_none _ _ _ _ (ev_skip _)). reflexivity. }
destruct (wordSem.clock s =? 0) eqn:Ec0.
{ injection Hev as <- <-. apply N.eqb_eq in Ec0.
exists 0, (empty_env (set_clock (clock T7 + 0) T7)), (SOME TimeOut). split; [apply N.le_0_l|]. split.
- rewrite Epre. unfold CALL. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + 0) T7) Hfind7). stk_fields.
rewrite Hc7, Ec0. reflexivity.
- cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env, T7. ws_fields. stk_fields. split; [rewrite Hffitp; symmetry; exact Hffi0|lia]. }
apply N.eqb_neq in Ec0.
set (hnd := SOME (2, (hc, (h1, h2)))) in *.
destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as [r s2] eqn:Ep.
change (wret_cont vs envs ret_code l1 l2 hnd r s2 = (res, s1)) in Hev.
assert (Hev' : (if wordSem.clock s =? 0 then
(SOME wordSem.TimeOut, wordSem.flush_state true
(wordSem.set_stack_max (wordSem.stack_max (wordSem.call_env args1 ss (wordSem.push_env envs hnd s))) (wordSem.set_stack [] s)))
else let '(r, s2) := wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) in
wret_cont vs envs ret_code l1 l2 hnd r s2) = (res, s1))
by (rewrite (proj2 (N.eqb_neq _ _) Ec0), Ep; exact Hev).
assert (Ecall : forall ck, evaluate (CALL, set_clock (clock T7 + ck) T7) =
match evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck) T7))) with
| (SOME (Result x), s2) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s2)
else evaluate (Seq Skip (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)), s2)
| (SOME (Exception x), s2) => if negb (bool_decide (x = Loc h1 h2)) then (SOME Error, s2) else evaluate (q4, s2)
| (NONE, s) => (SOME Error, s)
| (SOME (Break _), s) => (SOME Error, s)
| (SOME (Continue _), s) => (SOME Error, s)
| (res, s) => (res, s)
end).
{ intros ck. unfold CALL. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + ck) T7) Hfind7). stk_fields.
replace (clock T7 + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
assert (HsT7 : stack_space T7 = stack_space tp - sac) by (unfold T7; stk_fields; reflexivity).
destruct (stack_space T7 <? fs - sac) eqn:Eov3.
{ apply N.ltb_lt in Eov3. exists 0. eexists. eexists. split; [apply N.le_0_l|]. split.
- rewrite Epre, Ecall, ev_seq, ev_stackalloc. unfold dec_clock, set_var. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hustp'. cbn [negb].
replace (stack_space T7 <? fs - sac) with true by (symmetry; apply N.ltb_lt; exact Eov3). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs hnd args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev').
unfold empty_env, dec_clock, set_var, T7. stk_fields. rewrite Hffitp. exact Hffi0. }
apply N.ltb_ge in Eov3.
set (T8 := set_stack_space (stack_space T7 - (fs - sac)) (dec_clock (set_var 0 (Loc l1 l2) T7))).
assert (HT8 : state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) T8 (f' :: lens) 0).
{ apply (state_rel_callee ac k f' s tp lens envs hnd args1 ss fs svc sac (f + 3) S7 R7 xs l1 l2 args HPp HR7).
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_lt _ _) Hkn) in G.
pose proof (HGp (n0 DIV 2) ltac:(lia)) as G2. unfold stackSem.get_var in G2. rewrite G2. exact G.
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_ge _ _) Hkn) in G.
destruct G as [G Gk]. apply oEL_TAKE_SOME in G. rewrite N.add_0_r in G.
pose proof (oEL_SOME_lt _ _ _ G) as Gb. rewrite LENGTH_DROP' in Gb.
rewrite oEL_EL in G by (rewrite LENGTH_DROP'; lia).
rewrite HELp in G by lia. rewrite <- oEL_EL in G by (rewrite LENGTH_DROP'; lia).
replace (f + 3 - 1 - (n0 DIV 2 - k)) with (f - 1 - (n0 DIV 2 - k) + 3) by lia. exact G.
- rewrite HL7. reflexivity.
- rewrite HS7 in HD7. stk_fields. replace (stack_space tp - sac + 0 + sac) with (stack_space tp) in HD7 by lia. exact HD7.
- intros x Hx. rewrite HS7 in HEL7. stk_fields. rewrite !N.add_0_r in HEL7.
rewrite !oEL_EL by (rewrite LENGTH_DROP'; try rewrite <- HL7; stk_fields; lia). rewrite HEL7 by exact Hx. reflexivity.
- lia.
- exact Egv.
- exact Hargs.
- exists lx. exact Hxs.
- reflexivity.
- exact Hsv.
- exact Eov2.
- symmetry. exact Efs.
- exact Hthe.
- rewrite <- HsT7. exact Eov3. }
assert (Hr : r <> SOME wordSem.Error) by (intros ->; injection Hev as <- _; congruence).
pose proof (evaluate_mono _ _ _ _ Ep') as [Hbmp Hcdp].
pose proof (evaluate_mono _ _ _ _ E7') as [Hbm7 Hcd7].
assert (Hbm8 : bitmaps T8 = bitmaps T7) by reflexivity.
assert (Hcd8 : code T8 = code T7) by reflexivity.
assert (reached : call_child (Some(vs,(live,(ret_code,(l1,l2))))) dest args hnd s=Some(prog,wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))).
{ unfold call_child; rewrite Egv; cbn [wordSem.add_ret_loc]; rewrite Efc,Ecut; reflexivity. }
destruct (child _ _ reached Ec0 k fs svc r s2 T8 bs0 i0 bs4 i4 qb (f' :: lens)) as (ck & t1 & res1 & B & Eq1 & HRc).
{ split; [exact Ep|]. split; [exact Hr|]. split; [exact HT8|]. split; [exact Hpac1|]. split; [exact Hflat1|].
split; [exact Eqb|]. split; [exact Hi1|].
pose proof (isPREFIX_LENGTH' _ _ Hbm7) as Hlbm7. pose proof (isPREFIX_LENGTH' _ _ Hbmp) as Hlbmp.
rewrite Hbm8. split; [lia|]. split.
- eapply isPREFIX_TRANS; split; [exact Hi3|]. apply isPREFIX_DROP.
eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbmp|exact Hbm7].
- split.
+ pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. rewrite Hcd8.
apply (loc_check_SUBSET _ _ Hcd7), (loc_check_SUBSET _ _ Hcdp), (loc_check_SUBSET _ _ Hcd5), Hgl. cbn [get_labels]. right. exact Hz.
+ unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2. rewrite MAX_max. lia. }
assert (Ecb : forall ck', evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck') T7))) =
evaluate (qb, set_clock (clock T8 + ck') T8)).
{ intros ck'. rewrite ev_seq, ev_stackalloc. unfold dec_clock at 1, set_var at 1. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hustp'. cbn [negb].
replace (stack_space T7 <? fs - sac) with false by (symmetry; apply N.ltb_ge; exact Eov3).
unfold T8. rewrite <- call_state_eq by lia. reflexivity. }
assert (Hhcall : wordSem.handler (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s))) = LENGTH (wordSem.stack s))
by (unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock; ws_fields; reflexivity).
destruct (decide (OPTION_MAP compile_result r = res1)) as [<-|Hne1].
2:{ rewrite bd_true' in HRc by exact Hne1. destruct HRc as (-> & Hio1 & Hsl1).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]. split.
- rewrite Epre, Ecall, Ecb, Eq1. reflexivity.
- rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
destruct (wret_cont_mono _ _ _ _ _ _ _ _ _ _ Hev Hres) as [M1 M2].
split; [reflexivity|]. split; [eapply isPREFIX_TRANS; split; [exact Hio1|exact M1]|apply M2; exact Hsl1]. }
rewrite bd_neq_false in HRc.
destruct r as [[x ys|x y|bn|cn| | |fe|]|]; unfold wret_cont in Hev;
try (injection Hev as <- _; congruence);
try (match type of Hev with (SOME ?R, _) = _ =>
injection Hev as <- <-; exists ck, t1, (OPTION_MAP compile_result (SOME R)); split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]; split;
[rewrite Epre, Ecall, Ecb, Eq1; reflexivity|rewrite bd_neq_false; exact HRc] end).
- (* Result *)
destruct (negb ⌜x = Loc l1 l2⌝ || negb (LENGTH ys =? LENGTH vs)) eqn:Ex; [injection Hev as <- _; congruence|].
apply orb_false_iff in Ex as [Ex1 Ex2]. apply negb_false_iff in Ex1, Ex2. apply bool_decide_spec in Ex1. subst x.
apply N.eqb_eq in Ex2.
pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (Hkey & Hhnd & _). rewrite Hhcall in Hhnd.
unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hkey. ws_fields.
destruct (wordSem.stack s2) as [|[m l0' el' hnd'] st] eqn:Est2; [cbn in Hkey; contradiction|].
destruct hnd' as [hnd'|]; cbn [stack_swap.s_key_eq stack_swap.s_frame_key_eq] in Hkey; [|tauto].
destruct Hkey as (_ & Hmf & <- & <- & <-).
destruct (wordSem.pop_env s2) as [s3|] eqn:Epop; [|injection Hev as <- _; congruence].
pose proof Epop as pop. unfold wordSem.pop_env in Epop. rewrite Est2 in Epop. injection Epop as <-.
destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
set (s3 := wordSem.set_vars vs ys _) in Hev.
cbn [option_map compile_result] in HRc. destruct HRc as [HR1 Hys].
replace (LENGTH ys - (k - 1)) with (LENGTH vs + 1 - k) in HR1 by lia.
pose proof HR1 as HS1. sr_destr HS1. rewrite Est2 in Hsr1.
pose proof (stack_rel_cons_LEN_SOME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr1) as HLEN. rewrite !LENGTH_DROP' in HLEN.
destruct (evaluate_copy_ret_aux k (f + 3) (LENGTH vs + 1 - k) t1) as (t' & Ecr & S' & R' & Et' & HLS' & HSS' & HDS' & HG' & Hkeep & Hcp).
{ split; [exact Hus1|]. split; [lia|lia]. }
cbv zeta in Hcp. subst t'. stk_fields.
set (T9 := set_stack_space (stack_space t1 + (LENGTH vs + 1 - k) + 3)
(set_store Handler (EL (stack_space t1 + (LENGTH vs + 1 - k) + 2) S')
(set_var k (EL (stack_space t1 + (LENGTH vs + 1 - k) + 2) S')
(set_stack_space (stack_space t1 + (LENGTH vs + 1 - k)) (set_regs R' (set_stack S' t1)))))).
assert (HT9 : state_rel ac k f f' s3 T9 lens 0).
{ apply (state_rel_return_SOME ac k f f' s2 t1 lens _ _ el' _ h1 h2 st ys vs R' S' HR1 Hys Est2 Ex2 Hvs ltac:(clear - Hlv;lia) Hf'0 Hf).
- intros n0 Hn0. destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption.
- exact HLS'.
- exact HDS'.
- intros i Hi. pose proof (HG' i Hi) as G. unfold stackSem.get_var in G. stk_fields. exact G.
- exact Hkeep.
- exact Hcp. }
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
assert (Hcd9 : is_true (subspt (code t) (code T9))).
{ unfold T9. stk_fields. rewrite <- Hcodetp in Hcd5.
apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
assert (Hbm9 : is_true (isPREFIX (bitmaps t) (bitmaps T9))).
{ unfold T9. stk_fields. eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbmp|]. eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
destruct (follow _ _ _ _ ret_code s3 reached Ec0 Ep ltac:(cbn [call_follow]; rewrite pop; reflexivity) k f f' res s1 T9 bs1 n1 bs2 n2 q2 lens) as (ck' & t2 & res2 & B' & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HT9|]. split; [exact Hpac2|]. split; [exact Hflat2|].
split; [exact Ec2|]. split; [exact HLw1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm9) as Hlbm9. split; [lia|].
split; [rewrite <- HLw2; eapply isPREFIX_TRANS; split; [exact Hp4|]; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm9]|].
split; [|exact Hmax2].
intros z Hz. apply (loc_check_SUBSET _ _ Hcd9), Hlab.
assert (Hz2 : get_labels (copy_ret false true (k, (f, f')) vs (PopHandler false (k, (f, f')) q2)) z)
by (rewrite get_labels_copy_ret; unfold PopHandler; cbn [get_labels]; cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *; tauto).
cbn [get_labels] in Hz2 |- *. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
exists (ck + ck'), t2, res2. split; [apply N.add_le_mono; assumption|]. split.
+ rewrite Epre, Ecall, Ecb.
assert (HnT1 : SOME (Result (Loc l1 l2 : word_loc a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb].
rewrite (ev_seq_none _ _ _ _ (ev_skip _)), (evaluate_copy_ret_Seq' true k f f' vs (PopHandler false (k, (f, f')) q2)).
cbv zeta. unfold num_stack_ret.
rewrite ev_seq, evaluate_copy_ret_aux_clock, Ecr. cbn [PAIR_MAP I FST SND fst snd]. cbv iota beta.
rewrite evaluate_SeqStackFree by (stk_fields; split; [exact Hus1|clear - HLS' HLEN Hlv Hf Hf'0;lia]).
rewrite ev_seq, ev_stackfree. stk_fields. rewrite Hus1. cbn [negb].
replace (LENGTH S' <? stack_space t1 + (LENGTH vs + 1 - k)) with false by (symmetry; apply N.ltb_ge; clear - HLS' HLEN Hlv Hf Hf'0;lia).
cbv iota beta. unfold PopHandler. cbn [handler_slots].
rewrite ev_pophandler_q by (stk_fields; first [exact Hus1|exact Hust1|clear - HLS' HLEN Hlv Hf Hf'0;lia]).
exact Eq2.
+ assert (Hh3 : wordSem.handler s3 = wordSem.handler s) by (unfold s3, wordSem.set_vars; ws_fields; reflexivity).
rewrite Hh3 in HR2. exact HR2.
- (* Exception *)
unfold hnd in Hev. cbv iota beta in Hev.
destruct (negb ⌜x = Loc h1 h2⌝) eqn:Ex; [injection Hev as <- _; congruence|].
apply negb_false_iff, bool_decide_spec in Ex. subst x.
destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
cbn [option_map compile_result] in HRc. destruct HRc as (l0 & l & HR0 & HRl & HRy).
rewrite Hhcall, <- (state_rel_IMP_LENGTH _ _ _ _ _ _ _ _ H) in HR0.
rewrite LASTN_MORE in HR0 by (rewrite LENGTH_cons'; lia).
pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs hnd (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (_ & e0 & e & nn & ls & m & lss & Hlast & _ & (Hmf & Hloc2) & _ & Hhnd & _).
rewrite Hhcall in Hlast. unfold hnd, wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hlast.
ws_fields. rewrite LASTN_MORE in Hlast by (rewrite LENGTH_cons'; lia).
injection Hlast as Em Ee0 Ee Enn Els. subst e0 e nn. cbn in Hhnd.
assert (HT1 : state_rel ac k f f' (wordSem.set_var 2 y s2) t1 lens 0).
{ apply (state_rel_exc_handler ac k f f' s2 t1 lens l0 l y HR0 HRl HRy Hf'0 Hf).
intros n0 Hn0. rewrite Hloc2 in Hn0.
destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption. }
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
assert (Hcd1 : is_true (subspt (code t) (code t1))).
{ rewrite <- Hcodetp in Hcd5.
apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
assert (Hbm1' : is_true (isPREFIX (bitmaps t) (bitmaps t1))).
{ eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbmp|]. eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
destruct (follow _ _ _ _ hc (wordSem.set_var 2 y s2) reached Ec0 Ep eq_refl k f f' res s1 t1 bs2 n2 bs3 n3 q4 lens) as (ck' & t2 & res2 & B' & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HT1|]. split; [exact Hpac4|]. split; [exact Hflat4|].
split; [exact Ec4|]. split; [exact HLc1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm1') as Hlbm1. split; [lia|].
split; [rewrite <- HLc2, <- HLw2; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm1']|].
split; [|exact Hmax4].
intros z Hz. apply (loc_check_SUBSET _ _ Hcd1), Hlab.
cbn [get_labels]. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
exists (ck + ck'), t2, res2. split; [apply N.add_le_mono; assumption|]. split.
+ rewrite Epre, Ecall, Ecb.
assert (HnT1 : SOME (Exception (Loc h1 h2 : word_loc a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb]. exact Eq2.
+ assert (Hh3 : wordSem.handler (wordSem.set_var 2 y s2) = wordSem.handler s) by (unfold wordSem.set_var; ws_fields; exact Hhnd).
rewrite Hh3 in HR2. exact HR2.
}
injection Hcomp as <- <- <-.
destruct (evaluate_wLive ac k f f' lens live bs n q1 bs1 n1 s t4 envs) as (t5 & E5 & HP5 & H5 & HL5 & HS5 & HG5).
{ split; [exact Ewl|]. split; [intros x Hx; destruct (Hlive x (or_introl Hx)) as (? & ? & _); split; assumption|].
split; [intros x Hx; destruct (Hlive x (or_intror Hx)) as (? & ? & _); split; assumption|].
split; [exact H4|]. split; [lia|]. split; [exact Ecut|]. split; [exact Hbs1|]. split; [lia|].
eapply isPREFIX_TRANS; split; [exact Hp2|]. eapply isPREFIX_TRANS; split; [exact Hpre|]. apply isPREFIX_DROP; exact Hbm4. }
pose proof H5 as H5'. sr_destr H5'.
pose proof (evaluate_mono _ _ _ _ E5) as [Hbm5 Hcd5]. pose proof (isPREFIX_LENGTH' _ _ Hbm5) as Hlbm5.
cbn [StackArgs]. rewrite Hsac.
destruct (stack_space t5 <? sac) eqn:Eov2.
{ apply N.ltb_lt in Eov2. exists 0, (empty_env t5), (SOME (Halt (Word (n2w 2)))). split; [apply N.le_0_l|]. split.
- rewrite set_clock_add0, (ev_seq_none _ _ _ _ E4), (ev_seq_none _ _ _ _ E5), ev_seq, (ev_stackargs _ _ _ _ Hus0).
rewrite (proj2 (N.ltb_lt _ _) Eov2). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs NONE args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev).
unfold empty_env. stk_fields. exact Hffi0. }
apply N.ltb_ge in Eov2.
destruct (evaluate_stack_move k sac 0 (set_stack_space (stack_space t5 - sac) t5) f)
as (T7 & E7 & S7 & R7 & ET7 & HG7 & HL7 & HS7 & HD7 & HEL7).
{ stk_fields. split; [exact Hus0|]. split; [lia|exact HsF]. }
cbv zeta in HEL7. stk_fields. subst T7.
set (T7 := set_regs R7 (set_stack S7 (set_stack_space (stack_space t5 - sac) t5))) in *.
assert (E7' : evaluate (stack_move sac 0 f k (StackAlloc sac), t5) = (NONE, T7))
by (rewrite (ev_stackargs _ _ _ _ Hus0), (proj2 (N.ltb_ge _ _) Eov2); exact E7).
assert (HR7 : forall i, i <> k -> FLOOKUP R7 i = FLOOKUP (regs t5) i).
{ intros i Hi. pose proof (HG7 i Hi) as G. unfold stackSem.get_var, T7 in G. stk_fields. exact G. }
assert (Hfind7 : find_code dest' (regs T7 \\ 0) (code T7) = SOME (Seq (StackAlloc (fs - sac)) qb)).
{ apply (find_code_preserve dest' (regs t4) _ (code t4)); [exact Hfind|unfold T7; stk_fields; exact Hcd5|].
intros r Er. destruct (Hdr r Er) as [Hr0 Hrk]. unfold T7. stk_fields. rewrite DOMSUB_FLOOKUP_THM.
rewrite decide_False by congruence. rewrite HR7 by exact Hrk.
pose proof (HG5 r Hrk) as G. unfold stackSem.get_var in G. exact G. }
assert (Hc7 : clock T7 = wordSem.clock s) by (unfold T7; stk_fields; congruence).
assert (Epre : forall ck, evaluate (Seq q0 (Seq q1 (Seq (stack_move sac 0 f k (StackAlloc sac))
(Seq Skip (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE)))),
set_clock (clock t + ck) t) =
evaluate (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE,
set_clock (clock T7 + ck) T7)).
{ intros ck. rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E4 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E5 Hnt))).
rewrite (ev_seq_none _ _ _ _ (evaluate_add_clock ck _ _ _ _ (conj E7' Hnt))).
rewrite (ev_seq_none _ _ _ _ (ev_skip _)). reflexivity. }
destruct (wordSem.clock s =? 0) eqn:Ec0.
{ injection Hev as <- <-. apply N.eqb_eq in Ec0.
exists 0, (empty_env (set_clock (clock T7 + 0) T7)), (SOME TimeOut). split; [apply N.le_0_l|]. split.
- rewrite Epre, (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + 0) T7) Hfind7). stk_fields.
rewrite Hc7, Ec0. reflexivity.
- cbn [option_map compile_result]. rewrite bd_neq_false.
unfold wordSem.flush_state, empty_env, T7. ws_fields. stk_fields. split; [symmetry; exact Hffi0|lia]. }
apply N.eqb_neq in Ec0.
destruct (wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as [r s2] eqn:Ep.
change (wret_cont vs envs ret_code l1 l2 NONE r s2 = (res, s1)) in Hev.
assert (Hev' : (if wordSem.clock s =? 0 then
(SOME wordSem.TimeOut, wordSem.flush_state true
(wordSem.set_stack_max (wordSem.stack_max (wordSem.call_env args1 ss (wordSem.push_env envs NONE s))) (wordSem.set_stack [] s)))
else let '(r, s2) := wordSem.evaluate (prog, wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) in
wret_cont vs envs ret_code l1 l2 NONE r s2) = (res, s1))
by (rewrite (proj2 (N.eqb_neq _ _) Ec0), Ep; exact Hev).
assert (Ecall : forall ck, evaluate (Call (SOME (Seq Skip (copy_ret false false (k, (f, f')) vs q2), (0, (l1, l2)))) dest' NONE,
set_clock (clock T7 + ck) T7) =
match evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck) T7))) with
| (SOME (Result x), s2) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s2)
else evaluate (Seq Skip (copy_ret false false (k, (f, f')) vs q2), s2)
| (SOME (Exception x), s2) => (SOME (Exception x), s2)
| (NONE, s) => (SOME Error, s)
| (SOME (Break _), s) => (SOME Error, s)
| (SOME (Continue _), s) => (SOME Error, s)
| (res, s) => (res, s)
end).
{ intros ck. rewrite (ev_call_ret _ _ _ _ _ _ (set_clock (clock T7 + ck) T7) Hfind7). stk_fields.
replace (clock T7 + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia). reflexivity. }
assert (HsT7 : stack_space T7 = stack_space t5 - sac) by (unfold T7; stk_fields; reflexivity).
destruct (stack_space T7 <? fs - sac) eqn:Eov3.
{ apply N.ltb_lt in Eov3. exists 0. eexists. eexists. split; [apply N.le_0_l|]. split.
- rewrite Epre, Ecall, ev_seq, ev_stackalloc. unfold dec_clock, set_var. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hus0. cbn [negb].
replace (stack_space T7 <? fs - sac) with true by (symmetry; apply N.ltb_lt; exact Eov3). reflexivity.
- apply (call_ret_overflow ac k f f' s t5 lens envs NONE args1 ss fs prog vs ret_code l1 l2 res s1 _ HP5 Hthe ltac:(cbn; lia) Hgd Hres Hev').
unfold empty_env, dec_clock, set_var, T7. stk_fields. exact Hffi0. }
apply N.ltb_ge in Eov3.
set (T8 := set_stack_space (stack_space T7 - (fs - sac)) (dec_clock (set_var 0 (Loc l1 l2) T7))).
assert (HT8 : state_rel ac k fs svc (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) T8 (f' :: lens) 0).
{ apply (state_rel_callee ac k f' s t5 lens envs NONE args1 ss fs svc sac f S7 R7 xs l1 l2 args HP5 HR7).
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_lt _ _) Hkn) in G. exact G.
- intros n0 v Hl Hkn. destruct (Hloc0 n0 v Hl) as [_ G]. rewrite (proj2 (N.ltb_ge _ _) Hkn) in G.
destruct G as [G _]. apply oEL_TAKE_SOME in G. rewrite N.add_0_r in G. exact G.
- rewrite HL7. reflexivity.
- rewrite HS7 in HD7. stk_fields. replace (stack_space t5 - sac + 0 + sac) with (stack_space t5) in HD7 by lia. exact HD7.
- intros x Hx. rewrite HS7 in HEL7. stk_fields. rewrite !N.add_0_r in HEL7.
rewrite !oEL_EL by (rewrite LENGTH_DROP'; try rewrite <- HL7; stk_fields; lia). rewrite HEL7 by exact Hx. reflexivity.
- exact HsF.
- exact Egv.
- exact Hargs.
- exists lx. exact Hxs.
- reflexivity.
- exact Hsv.
- exact Eov2.
- symmetry. exact Efs.
- exact Hthe.
- rewrite <- HsT7. exact Eov3. }
assert (Hr : r <> SOME wordSem.Error) by (intros ->; injection Hev as <- _; congruence).
pose proof (evaluate_mono _ _ _ _ E7') as [Hbm7 Hcd7].
assert (Hbm8 : bitmaps T8 = bitmaps T7) by reflexivity.
assert (Hcd8 : code T8 = code T7) by reflexivity.
assert (reached : call_child (Some(vs,(live,(ret_code,(l1,l2))))) dest args None s=Some(prog,wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))).
{ unfold call_child; rewrite Egv; cbn [wordSem.add_ret_loc]; rewrite Efc,Ecut; reflexivity. }
destruct (child _ _ reached Ec0 k fs svc r s2 T8 bs0 i0 bs4 i4 qb (f' :: lens)) as (ck & t1 & res1 & B & Eq1 & HRc).
{ split; [exact Ep|]. split; [exact Hr|]. split; [exact HT8|]. split; [exact Hpac1|]. split; [exact Hflat1|].
split; [exact Eqb|]. split; [exact Hi1|].
pose proof (isPREFIX_LENGTH' _ _ Hbm7) as Hlbm7.
rewrite Hbm8. split; [lia|]. split.
- eapply isPREFIX_TRANS; split; [exact Hi3|]. apply isPREFIX_DROP.
eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|exact Hbm7].
- split.
+ pose proof (find_code_IMP_get_labels _ _ _ _ Hfind) as Hgl. intros z Hz. rewrite Hcd8.
apply (loc_check_SUBSET _ _ Hcd7), (loc_check_SUBSET _ _ Hcd5), Hgl. cbn [get_labels]. right. exact Hz.
+ unfold svc. pose proof (N.div_mod (wordLang.max_var prog) 2 ltac:(lia)) as D1.
pose proof (N.mod_lt (wordLang.max_var prog) 2 ltac:(lia)) as D2. rewrite MAX_max. lia. }
assert (Ecb : forall ck', evaluate (Seq (StackAlloc (fs - sac)) qb, dec_clock (set_var 0 (Loc l1 l2) (set_clock (clock T7 + ck') T7))) =
evaluate (qb, set_clock (clock T8 + ck') T8)).
{ intros ck'. rewrite ev_seq, ev_stackalloc. unfold dec_clock at 1, set_var at 1. stk_fields.
unfold T7 at 1. stk_fields. rewrite Hus0. cbn [negb].
replace (stack_space T7 <? fs - sac) with false by (symmetry; apply N.ltb_ge; exact Eov3).
unfold T8. rewrite <- call_state_eq by lia. reflexivity. }
assert (Hhcall : wordSem.handler (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s))) = wordSem.handler s)
by (unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock; ws_fields; reflexivity).
destruct (decide (OPTION_MAP compile_result r = res1)) as [<-|Hne1].
2:{ rewrite bd_true' in HRc by exact Hne1. destruct HRc as (-> & Hio1 & Hsl1).
exists ck, t1, (SOME (Halt (Word (n2w 2)))). split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]. split.
- rewrite Epre, Ecall, Ecb, Eq1. reflexivity.
- rewrite bd_true' by (destruct res as [r0|]; [cbn; intros E; injection E as E; apply (compile_result_NOT_2 r0 Hgd), E|discriminate]).
destruct (wret_cont_mono _ _ _ _ _ _ _ _ _ _ Hev Hres) as [M1 M2].
split; [reflexivity|]. split; [eapply isPREFIX_TRANS; split; [exact Hio1|exact M1]|apply M2; exact Hsl1]. }
rewrite bd_neq_false in HRc.
destruct r as [[x ys|x y|bn|cn| | |fe|]|]; unfold wret_cont in Hev;
try (injection Hev as <- _; congruence);
try (match type of Hev with (SOME ?R, _) = _ =>
injection Hev as <- <-; exists ck, t1, (OPTION_MAP compile_result (SOME R)); split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]; split;
[rewrite Epre, Ecall, Ecb, Eq1; reflexivity|rewrite bd_neq_false; exact HRc] end).
- (* Result *)
destruct (negb ⌜x = Loc l1 l2⌝ || negb (LENGTH ys =? LENGTH vs)) eqn:Ex; [injection Hev as <- _; congruence|].
apply orb_false_iff in Ex as [Ex1 Ex2]. apply negb_false_iff in Ex1, Ex2. apply bool_decide_spec in Ex1. subst x.
apply N.eqb_eq in Ex2.
pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (Hkey & Hhnd & _). rewrite Hhcall in Hhnd.
unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hkey. ws_fields.
destruct (wordSem.stack s2) as [|[m l0' el' hnd'] st] eqn:Est2; [cbn in Hkey; contradiction|].
destruct hnd' as [hnd'|]; cbn [stack_swap.s_key_eq stack_swap.s_frame_key_eq] in Hkey; [tauto|].
destruct Hkey as (_ & Hmf & <- & <-).
destruct (wordSem.pop_env s2) as [s3|] eqn:Epop; [|injection Hev as <- _; congruence].
pose proof Epop as pop. unfold wordSem.pop_env in Epop. rewrite Est2 in Epop. injection Epop as <-.
destruct (⌜_⌝) eqn:Edom in Hev; [|injection Hev as <- _; congruence].
set (s3 := wordSem.set_vars vs ys _) in Hev.
cbn [option_map compile_result] in HRc. destruct HRc as [HR1 Hys].
replace (LENGTH ys - (k - 1)) with (LENGTH vs + 1 - k) in HR1 by lia.
pose proof HR1 as HS1. sr_destr HS1. rewrite Est2 in Hsr1.
pose proof (stack_rel_cons_LEN_NONE _ _ _ _ _ _ _ _ _ _ _ _ Hsr1) as HLEN. rewrite !LENGTH_DROP' in HLEN.
destruct (evaluate_copy_ret_aux k f (LENGTH vs + 1 - k) t1) as (t' & Ecr & S' & R' & Et' & HLS' & HSS' & HDS' & HG' & Hkeep & Hcp).
{ split; [exact Hus1|]. split; [lia|lia]. }
cbv zeta in Hcp. subst t'. stk_fields.
set (T9 := set_stack_space (stack_space t1 + (LENGTH vs + 1 - k)) (set_regs R' (set_stack S' t1))).
assert (HT9 : state_rel ac k f f' s3 T9 lens 0).
{ apply (state_rel_return_NONE ac k f f' s2 t1 lens _ _ el' st ys vs R' S' HR1 Hys Est2 Ex2 Hvs ltac:(clear - Hlv;lia) Hf'0 Hf).
- intros n0 Hn0. destruct (Hlive n0 (cut_envs_frame_dom _ _ _ _ _ _ Ecut (eq_sym Hmf) Hn0)) as (? & ? & _). split; assumption.
- exact HLS'.
- exact HDS'.
- intros i Hi. pose proof (HG' i Hi) as G. unfold stackSem.get_var in G. stk_fields. exact G.
- exact Hkeep.
- exact Hcp. }
pose proof (evaluate_mono _ _ _ _ Eq1) as [Hbmq Hcdq]. stk_fields.
pose proof (wordSem.evaluate_clock _ _ _ _ Ep) as [Hck2 Htd2].
assert (Hcd9 : is_true (subspt (code t) (code T9))).
{ unfold T9. stk_fields. apply (subspt_trans _ _ _ (conj Hcd4 (subspt_trans _ _ _ (conj Hcd5 (subspt_trans _ _ _ (conj Hcd7 Hcdq)))))). }
assert (Hbm9 : is_true (isPREFIX (bitmaps t) (bitmaps T9))).
{ unfold T9. stk_fields. eapply isPREFIX_TRANS; split; [exact Hbm4|]. eapply isPREFIX_TRANS; split; [exact Hbm5|].
eapply isPREFIX_TRANS; split; [exact Hbm7|exact Hbmq]. }
destruct (follow _ _ _ _ ret_code s3 reached Ec0 Ep ltac:(cbn [call_follow]; rewrite pop; reflexivity) k f f' res s1 T9 bs1 n1 bs2 n2 q2 lens) as (ck' & t2 & res2 & B' & Eq2 & HR2).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact HT9|]. split; [exact Hpac2|]. split; [exact Hflat2|].
split; [exact Ec2|]. split; [exact HLw1|]. pose proof (isPREFIX_LENGTH' _ _ Hbm9) as Hlbm9. split; [lia|].
split; [rewrite <- HLw2; eapply isPREFIX_TRANS; split; [exact Hpre|apply isPREFIX_DROP; exact Hbm9]|].
split; [|exact Hmax2].
intros z Hz. apply (loc_check_SUBSET _ _ Hcd9), Hlab.
assert (Hz2 : get_labels (if num_stack_ret k vs =? 0 then q2 else Seq (copy_ret_aux k f (num_stack_ret k vs)) (SeqStackFree (num_stack_ret k vs) q2)) z)
by (change (get_labels (copy_ret false false (k, (f, f')) vs q2) z); rewrite get_labels_copy_ret; exact Hz).
cbn [get_labels]. cbv [pred_set.UNION pred_set.INSERT pred_set.IN pred_set.EMPTY] in *. tauto. }
exists (ck + ck'), t2, res2. split; [apply N.add_le_mono; assumption|]. split.
+ rewrite Epre, Ecall, Ecb.
assert (HnT1 : SOME (Result (Loc l1 l2 : word_loc a)) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck' _ _ _ _ (conj Eq1 HnT1)) as Ea. stk_fields.
rewrite set_clock_set_clock, <- N.add_assoc in Ea. rewrite Ea. cbn [option_map compile_result]. cbv iota beta.
rewrite bool_decide_eq_true_2 by reflexivity. cbn [negb].
rewrite (ev_seq_none _ _ _ _ (ev_skip _)), evaluate_copy_ret_Seq'. cbv zeta. unfold num_stack_ret.
rewrite ev_seq, evaluate_copy_ret_aux_clock, Ecr. cbn [PAIR_MAP I FST SND fst snd]. cbv iota beta.
rewrite evaluate_SeqStackFree by (stk_fields; split; [exact Hus1|clear - HLS' HLEN Hlv Hf Hf'0;lia]).
rewrite ev_seq, ev_stackfree. stk_fields. rewrite Hus1. cbn [negb].
replace (LENGTH S' <? stack_space t1 + (LENGTH vs + 1 - k)) with false by (symmetry; apply N.ltb_ge; clear - HLS' HLEN Hlv Hf Hf'0;lia).
cbv iota beta. exact Eq2.
+ assert (Hh3 : wordSem.handler s3 = wordSem.handler s).
{ unfold s3, wordSem.set_vars. ws_fields. rewrite Hhnd. reflexivity. }
rewrite Hh3 in HR2. exact HR2.
- (* Exception *)
injection Hev as <- <-. exists ck, t1, (SOME (Exception x)). split; [eapply N.le_trans; [exact B|apply N.le_add_r]|]. split; [rewrite Epre, Ecall, Ecb, Eq1; reflexivity|].
cbn [option_map compile_result]. rewrite bd_neq_false. destruct HRc as (l0 & l & HR0 & HR1 & HR2).
exists l0, l. split; [|split; [exact HR1|exact HR2]].
rewrite Hhcall in HR0.
assert (Hhl : wordSem.handler s + 1 <= LENGTH lens).
{ pose proof (stack_swap.evaluate_stack_swap prog (wordSem.call_env args1 ss (wordSem.push_env envs NONE (wordSem.dec_clock s)))) as Hsw.
rewrite Ep in Hsw. destruct Hsw as (Hlt & e0 & e & nn & ls & m & lss & Hlast & _).
rewrite Hhcall in Hlt, Hlast. unfold wordSem.call_env, wordSem.push_env, wordSem.env_to_list, wordSem.dec_clock in Hlt, Hlast.
ws_fields. rewrite LENGTH_cons' in Hlt. rewrite (state_rel_IMP_LENGTH _ _ _ _ _ _ _ _ H).
destruct (decide (wordSem.handler s = LENGTH (wordSem.stack s))) as [E|E]; [|lia].
rewrite E in Hlast. rewrite LASTN_MORE in Hlast by (rewrite LENGTH_cons'; lia). discriminate. }
rewrite LASTN_cons_lt in HR0 by lia. exact HR0.
Qed.
End Returning.
End Qz214.

Module Qz215.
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
Import Qz20f Qz211 Qz214 Qz213 Qz20d.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import consts.
Section Calls.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F).
Lemma child_fields ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
wordSem.code x=wordSem.code s /\ wordSem.clock x=wordSem.clock s-1 /\
exists idx n, lookup idx (wordSem.code s)=Some(n,p).
Proof.
unfold call_child. destruct (wordSem.get_vars args s) as [xs|]; [|discriminate].
destruct (wordSem.find_code _ _ _ _) as [[ys [q ss]]|] eqn:D; [|discriminate].
destruct (proj1 (wfind_code_props _ _ _ _ _ _ _ D)) as (idx & n & found).
destruct ret as [[vs [live labels]]|].
- destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|]; [|discriminate].
intros E; injection E as <- <-. split.
+ unfold wordSem.call_env; cbn. pose proof (push_env_const envs h (wordSem.dec_clock s)) as A; intuition.
+ split; [unfold wordSem.call_env; cbn; rewrite wordSem.push_env_clock; reflexivity|eauto].
- intros E; injection E as <- <-. split; [reflexivity|split; [reflexivity|eauto]].
Qed.
Lemma follow_fields ret h r u p y : call_follow ret h r u=Some(p,y) ->
wordSem.code y=wordSem.code u /\ wordSem.clock y=wordSem.clock u.
Proof.
unfold call_follow. destruct ret as [[vs [live [q labels]]]|],r as [[| | | | | | |]|]; try discriminate.
all: repeat match goal with |- context[match ?t with _=>_ end]=>destruct t eqn:? end; try discriminate;
intros E; injection E as <- <-.
all: try (split; reflexivity).
all: match goal with H:wordSem.pop_env _=Some _ |- _=>pose proof (pop_env_code_gc_fun_clock _ _ H) as A end.
all: unfold wordSem.set_vars; cbn; intuition.
Qed.
Lemma call_path ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match call_follow ret h r u with
| None=>v=u
| Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C nz body parent ok. unfold call_child in C. wev parent.
destruct (wordSem.get_vars args s) as [xs|]; [|discriminate C].
destruct (wordSem.bad_dest_args dest args); [injection parent as <- _; contradiction|].
destruct (wordSem.find_code _ _ _ _) as [[ys [q ss]]|]; [|discriminate C].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|]; [|discriminate C].
injection C as <- <-. rewrite (proj2 (N.eqb_neq _ _) nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as [[loc vals|loc val| | | | | |]|]; cbn [call_follow]; try (injection parent as <- <-; first [contradiction|reflexivity]).
+ destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.pop_env u) as [y|]; [|injection parent as <- _; contradiction].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
+ destruct h as [[hv [handler [lab1 lab2]]]|]; [|injection parent as <- <-; reflexivity].
destruct (negb _); [injection parent as <- _; contradiction|].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
- injection C as <- <-. destruct (bool_decide _); [|injection parent as <- _; contradiction].
rewrite (proj2 (N.eqb_neq _ _) nz),body in parent.
destruct (wordSem.bad_fun_return r); injection parent as <- <-; reflexivity.
Qed.
Lemma call_components ac ret dest args h s bc kc :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal bc ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal kc ac (q,y)) ->
bounded_goal (bc+kc) ac (wordLang.Call ret dest args h,s).
Proof.
destruct ret as [[vs [live [q [l1 l2]]]]|].
- apply returning_price.
- intros body _. eapply widen; [apply N.le_add_r|now apply tail_price].
Qed.
Lemma budget_call ac R b ret dest args h s :
(forall p x, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 -> bounded_goal (budget R R p x) ac (p,x)) ->
(forall p x r u q y, call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> call_follow ret h r u=Some(q,y) -> bounded_goal (budget R b q y) ac (q,y)) ->
bounded_goal (budget R b (wordLang.Call ret dest args h) s) ac (wordLang.Call ret dest args h,s).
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
assert (B : forall q y, call_child ret dest args h s=Some(q,y) -> wordSem.clock s<>0 -> bounded_goal (budget R R p x) ac (q,y)).
{ intros q y found nz. rewrite C in found; injection found as <- <-. exact (body p x eq_refl nz). }
destruct (call_follow ret h r u) as [[q y]|] eqn:K.
- pose proof (proj2 (follow_fields _ _ _ _ _ _ K)) as Yc.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ path)) as Vc.
eapply widen with (b:=budget R R p x + budget R b q y).
+ unfold budget. rewrite E,D,path; cbn [snd]. rewrite Xc,Yc.
replace (wordSem.clock s-wordSem.clock v) with (1+((wordSem.clock s-1)-wordSem.clock u)+(wordSem.clock u-wordSem.clock v)) by lia.
rewrite !N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-.
rewrite K in next; injection next as <- <-. exact (cont _ _ _ _ _ _ eq_refl nz E K).
- subst v. eapply widen with (b:=budget R R p x + 0).
+ unfold budget. rewrite E,D; cbn [snd]. rewrite Xc.
replace (wordSem.clock s-wordSem.clock u) with (1+((wordSem.clock s-1)-wordSem.clock u)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia.
+ apply call_components; [exact B|]. intros p' x' r' u' q' y' found nz run next.
rewrite C in found; injection found as <- <-. rewrite E in run; injection run as <- <-. congruence.
Qed.
End Calls.
End Qz215.

Module Qz216.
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
Import Qz20e Qz211 Qz210 Qz20f Qz213 Qz215 Qz20d.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Soundness.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F).
Lemma continuation_price ret dest args h b r u q y :
segment_price (wordLang.Call ret dest args h)=Some b -> call_follow ret h r u=Some(q,y) ->
exists d, segment_price q=Some d /\ d<=b.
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
Theorem segment_simulation ac rate cap : forall p s b,
wordSem.clock s<=cap -> priced_code (wordSem.code s) rate ->
segment_price p=Some b -> b<=rate -> bounded_goal (budget rate b p s) ac (p,s).
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind; intros st0 base S table price within;
try solve [eapply widen; [unfold budget; apply N.le_add_r|apply primitive_simulation; exact price]].
- apply budget_call.
+ intros q x C nz. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (table _ _ _ found) as (d & D & le). eapply widen with (b:=budget rate d q x).
* unfold budget; now apply N.add_le_mono_r.
* eapply (lower (wordSem.clock x)); [lia|apply N.le_refl|now rewrite code|exact D|exact le].
+ intros p x r u q y C nz E K. destruct (child_fields _ _ _ _ _ _ _ C) as (code & clk & idx & n & found).
destruct (table _ _ _ found) as (d & D & le). destruct (continuation_price _ _ _ _ _ _ _ _ _ price K) as (e & Q & bound).
destruct (follow_fields _ _ _ _ _ _ K) as [Yc Yk]. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) rate) by now rewrite code.
pose proof (priced_code_preserved _ _ _ _ _ _ T D E) as Ucode.
eapply widen with (b:=budget rate e q y); [unfold budget; now apply N.add_le_mono_r|].
eapply (lower (wordSem.clock y)); [lia|apply N.le_refl|now rewrite Yc,Ucode|exact Q|lia].
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. apply budget_sequence.
+ apply IHp1; try assumption; auto; lia.
+ intros u E. pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)). apply IHp2; try exact eq_refl; try lia.
now rewrite (priced_code_preserved _ _ _ _ _ _ table B E).
- cbn [segment_price] in price. unfold combine in price.
destruct (segment_price p1) as [b|] eqn:B,(segment_price p2) as [d|] eqn:D; try discriminate.
injection price as <-. apply budget_branch; [apply IHp1|apply IHp2]; try assumption; try reflexivity; lia.
- apply budget_loop; [exact within| |].
+ intros x C. apply IHp; [rewrite (proj1 (wcut_state_fields _ _ _ C)); exact S|now rewrite (cut_code _ _ _ C)|exact price|exact within].
+ intros x r u C E again nz. pose proof (proj1 (wcut_state_fields _ _ _ C)) as clk.
pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ E)) as Uc.
assert (T : priced_code (wordSem.code x) rate) by now rewrite (cut_code _ _ _ C).
pose proof (priced_code_preserved _ base p _ _ _ T price E) as Ucode.
apply (lower (wordSem.clock (wordSem.dec_clock u))); [unfold wordSem.dec_clock; ws_fields; lia|apply N.le_refl|change (priced_code (wordSem.code u) rate); now rewrite Ucode|exact price|exact within].
Qed.
Corollary entry_simulation ac ds rate dest args s :
program_rate ds=Some rate -> wordSem.code s=fromAList ds ->
bounded_goal (rate*wordSem.clock s) ac (wordLang.Call None dest args None,s).
Proof.
intros score table. eapply widen with (b:=budget rate 0 (wordLang.Call None dest args None) s).
- unfold budget; rewrite N.add_0_l; apply N.mul_le_mono_l; lia.
- eapply (segment_simulation ac rate (wordSem.clock s)); [apply N.le_refl|rewrite table; exact (program_rate_sound ds rate score)|reflexivity|apply N.le_0_l].
Qed.
End Soundness.
End Qz216.

Module Qz217.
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
Import Qz216 Qz211.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ds rate ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
program_rate ds=Some rate -> wordSem.code s=fromAList ds ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=rate*wordSem.clock s /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ds rate ac start s k res s1 t lens price code (Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct (entry_simulation ac ds rate (SOME start) [0] s price code k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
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
End Qz217.

Module Qz218.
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
End Qz218.

Module Qz219.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz20c Qz212 Qz217.



Import Qz1de.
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
End Qz219.

Module Qz21a.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz20c Qz212 Qz217.



Import Qz218 Qz219.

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
Import Qz1de.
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
End Qz21a.

Module Qz21b.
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
End Qz21b.

Module Qz21c.
Import Base.
Import Qz21b.


Example raw_allocation_free : List.forallb (fun f=>fixed_program (snd f)) RawCalls.rawCalls=true.
Proof. vm_compute. reflexivity. Qed.
End Qz21c.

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
Import Qz21b.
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

Module Qz21e.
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
Import Qz202 Qz206 Qz1f Qz1d Qz22.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz209 Qz207.



Import FrontendWords.
Import Qz20a Qz20b.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz20c Qz212 Qz217.



Import Qz218 Qz219.

Import stackSem.
Import Qz21a Qz21c Qz21b ExactAllocation.

Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList RawCalls.rawCalls ->
(forall i, fst (snd (stackSem.compile_oracle s i))=[]) -> fixed_table s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L; apply ALOOKUP_In in L.
pose proof raw_allocation_free as approved. apply List.forallb_forall with (x:=(idx,p)) in approved; [exact approved|exact L].
- intros i k p H; rewrite oracle in H; discriminate.
Qed.
Import Qz1de.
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
End Qz21e.

Module Qz21f.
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
End Qz21f.
