From Candidate Require Import ProofBatch0000 ProofBatch0164 ProofBatch0001 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0119 ProofBatch0003 ProofBatch0008 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0019 ProofBatch0025 ProofBatch0009 ProofBatch0039 ProofBatch0004 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0010 ProofBatch0162 ProofBatch0155 ProofBatch0042 ProofBatch0156 ProofBatch0060 ProofBatch0006 ProofBatch0015 ProofBatch0022 ProofBatch0030 ProofBatch0031 ProofBatch0047 ProofBatch0033 ProofBatch0013 ProofBatch0032 ProofBatch0038 ProofBatch0040 ProofBatch0049 ProofBatch0044 ProofBatch0035 ProofBatch0026 ProofBatch0139 ProofBatch0041 ProofBatch0075 ProofBatch0157 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0054 ProofBatch0051 ProofBatch0084 ProofBatch0067 ProofBatch0078 ProofBatch0043 ProofBatch0112 ProofBatch0093 ProofBatch0062 ProofBatch0136 ProofBatch0071 ProofBatch0134 ProofBatch0126 ProofBatch0130 ProofBatch0137 ProofBatch0125 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0068 ProofBatch0138 ProofBatch0149 ProofBatch0150 ProofBatch0103 ProofBatch0073 ProofBatch0076 ProofBatch0063 ProofBatch0055 ProofBatch0065 ProofBatch0120 ProofBatch0129 ProofBatch0124 ProofBatch0070 ProofBatch0077 ProofBatch0105 ProofBatch0133 ProofBatch0052 ProofBatch0023 ProofBatch0046 ProofBatch0094 ProofBatch0090 ProofBatch0056 ProofBatch0053 ProofBatch0036 ProofBatch0024 ProofBatch0029 ProofBatch0050 ProofBatch0016 ProofBatch0028 ProofBatch0045 ProofBatch0034 ProofBatch0089 ProofBatch0095 ProofBatch0132 ProofBatch0118 ProofBatch0061 ProofBatch0059 ProofBatch0081 ProofBatch0082 ProofBatch0096 ProofBatch0088 ProofBatch0102 ProofBatch0097 ProofBatch0091 ProofBatch0140 ProofBatch0131 ProofBatch0127 ProofBatch0123 ProofBatch0116 ProofBatch0106 ProofBatch0086 ProofBatch0087 ProofBatch0027 ProofBatch0128 ProofBatch0142 ProofBatch0141 ProofBatch0072 ProofBatch0021 ProofBatch0152 ProofBatch0011 ProofBatch0066 ProofBatch0148 ProofBatch0020 ProofBatch0158 ProofBatch0163 ProofBatch0159 ProofBatch0161 ProofBatch0146 ProofBatch0160 ProofBatch0151 ProofBatch0083 ProofBatch0099 ProofBatch0101 ProofBatch0064 ProofBatch0121 ProofBatch0145 ProofBatch0117.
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
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_rawcall word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang stack_alloc data_to_word word_to_word lab_to_target wordConvs.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word panLang pan_simp pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel BaselineArtifactLayout Challenge NatE Observations Parameters SourceOrder SourceAllocation.
From InitE.Guest Require HostMemory GasLimit Ast Basic.
From InitE.Compilation Require FrontendCrep FrontendLoops Stack FrontendWords WordPipeline CompilerConfig RawCalls StackAllocation StackRemoval StackNames Sections Frontend FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.cakeml.compiler.backend.semantics Require wordSem stackSem stackProps labSem targetSem labProps backendProps targetProps.
From Galette.cakeml.compiler.backend.proofs Require stack_rawcallProof stack_allocProof stack_removeProof stack_namesProof stack_to_labProof word_gcFunctions lab_filterProof backendProof word_simpProof data_to_word_gcProof.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require state_rel gc comp_semantics.
From Stdlib Require Setoid Lia ZArith List Relations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapCopyChecked BootstrapInstalledMemory NativeEntryResources PackedWordMemory InstallationDomains SourceMemoryInstallation BootstrapMemory BaselineCertificate.
From InitE.Target Require RegisterNameFacts Configuration.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.num.extra_theories Require bit.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.

Module QdNx.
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

Import QaA0.

Import QaCg.
Import Qbco.
Local Open Scope fmap_scope.
Import Qbcs QbfY.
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
Lemma pay_body ctx live (p:crepLang.prog a) k (t:loopSem.state a F) n q u:
evaluate(compile ctx live p,set_clock n t)=(q,u) ->
evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn [cticks compile];rewrite evaluate_eqn;cbn [evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn [evaluate_body clock set_clock].
rewrite (proj2(N.eqb_neq (n+N.of_nat (Datatypes.S k)) 0) ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn [clock set_clock].
replace (n+N.of_nat (Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation (s : crepSem.state a F) caltyp fname argexps callee handler :
(forall p st, call_entry s fname argexps p st -> simulation_within p st callee) ->
(forall rts eid ph p st u, caltyp=Some (rts,Some (eid,ph)) -> call_entry s fname argexps p st ->
crepSem.evaluate (p,st)=(Some (crepSem.Exception eid),u) ->
simulation_within ph (crepSem.set_locals (crepSem.locals s) u) handler) ->
simulation_within (crepLang.Call caltyp fname argexps) s
(comparisons argexps + (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) + callee + call_exit_price caltyp handler).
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
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct (proj2 R4 fname ns _ Ebill) as (loc & len & Hf & Hlen & _).
apply N.eqb_eq in Elen.
cbn [compile].
destruct (compile_exps ctxt (vmax ctxt + 1) l argexps) as [p [les [tmp nl]]] eqn:C.
destruct (call_args (charge s) t ctxt l argexps args p les tmp nl Hr0 (eq_trans (f_equal (fun e=>OPT_MMAP e argexps) (eval_charge s)) Ea) C)
as (ck1 & st2 & Eargs & Hgv & S1 & S2 & S3 & S4 & S5 & Hlles).
change (state_rel s st2) in S1.
change (code_rel ctxt (crepSem.code s) (code st2)) in S4.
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
set (body := ocompile nctxt (list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert (Hlns : LENGTH lns = len) by (unfold lns; apply LENGTH_GENLIST_c).
assert (Hcode2 : lookup loc (code st2) = SOME (lns, body)).
{ destruct (proj2 S4 fname ns _ Ebill) as (loc' & len' & Hf' & Hlen' & Hlook').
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
{  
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
destruct (call_preserve_state_code_locals_rel ns lns args (charge s) st2 ctxt l fname argexps (cticks(entry_fee fname)prog) loc
(conj Edn (conj Hdl (conj HL1 (conj HL2
(conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj Ebill (conj Hf' (eq_trans (f_equal (fun e=>MAP e argexps) (eval_charge s)) Hm)))))))))))))
as (C1 & C2 & C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert (Hrbne : rb <> SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as <- _. congruence. }
assert (entered : call_entry s fname argexps prog sb).
{ exists args,ns; repeat (split; [assumption|]); reflexivity. }
destruct (proj2 (execution_price prog sb callee) (child prog sb entered) rb stb tb nctxt (list_to_num_set lns)
Eb Hrbne Hrb) as (raw & q & t1 & B2 & T0 & Q1 & Q2 & Q3 & Q4 & Eq & P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt (list_to_num_set lns) (cticks(entry_fee fname)prog),
set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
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
-  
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
-  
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
-  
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
-  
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
End QdNx.

Module QbrR.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QbfY Qb8P QdNx.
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
| crepLang.If e q r => edge_price s e q r (grade_layer lower q s) (grade_layer lower r s)
| crepLang.While e q => loop_grade (grade_layer lower q) (lower p) e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade (fuel : nat) : grader :=
match fuel with
| Datatypes.O => grade_layer (fun _ _=>0)
| Datatypes.S n => grade_layer (execution_grade n) end.
Definition crep_steps p (s : crepSem.state a F) := execution_grade (N.to_nat (crepSem.clock s)) p s.
Lemma call_grade_sound (lower : grader) s k name es :
(forall p st, crepSem.clock st<crepSem.clock s -> simulation_within p st (lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within (crepLang.Call k name es) s (comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc).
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
try solve [apply source_block_simulation; [reflexivity|exact Logic.I]]; cbn [grade_layer].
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
End QbrR.

Module QdNy.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QbfY Qb8P Qcii.
Import QbrR.
Section Free.
Context {a:N} {F:Type}.
Definition rebate(p:crepLang.prog a):N:=match p with crepLang.Tick|crepLang.Seq crepLang.Tick crepLang.Tick=>1|_=>0 end.
Fixpoint free_layer (lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => declaration_price s v e (free_layer lower q)
| crepLang.Seq q r => sequence_price q s (free_layer lower q s-rebate q) (free_layer lower r)
| crepLang.If e q r => edge_price s e q r (free_layer lower q s) (free_layer lower r s)
| crepLang.While e q => loop_grade (free_layer lower q) (lower p) e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade (fuel : nat) : grader :=
match fuel with
| Datatypes.O => free_layer (fun _ _=>0)
| Datatypes.S n => free_layer (free_grade n) end.
Definition free_steps p (s : crepSem.state a F) := free_grade (N.to_nat (crepSem.clock s)) p s.
End Free.
End QdNy.

Module QdNz.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QbfY Qb8P QbrR.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import QdNy.
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg (p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q (seg r post)-rebate q
| crepLang.If e q r => comparison_cost e + N.max (seg q (post+1)) (seg r (post+1))
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some (_,None)=>(1+fee name+(post-rate)-rate) | Some (_,Some (_,h))=>(3+fee name+N.max (post-rate) (seg h post)-rate) end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint ticks_only (p:crepLang.prog a):bool:=match p with
|crepLang.Tick=>true |crepLang.Seq x y=>ticks_only x && ticks_only y |_=>false end.
Fixpoint surplus (p:crepLang.prog a)(post:N):N:=match p with
|crepLang.Tick=>rate-post
|crepLang.Seq x y=>surplus x (seg y post)+(if ticks_only x then surplus y post else 0)
|crepLang.Dec _ _ x=>surplus x post
|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max (cycles q) (cycles r)
| crepLang.While e q => N.max (comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => cycles h
| _=>0 end.
Definition due (r:option(crepSem.result a)) post:N:=match r with None=>post
| Some (crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
invoice name p<=fee name /\ cycles p<=rate.
Lemma ticks_none p (s:crepSem.state a F) r t:ticks_only p=true ->
crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;
rewrite crepSem.evaluate_eqn in E;cbn [crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+ injection E as <- <-;exact(IHp1 _ _ _ L A G).
+ exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as <- _;congruence.
Qed.
Definition segment_bound (g : @grader a F) cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
g p s + due r post + surplus p post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower (crepLang.Call k name es) s + due r post <= seg (crepLang.Call k name es) post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn [free_layer]; unfold call_parts; cbn [seg].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ injection E as <- <-;congruence. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid 0 C loops_p ltac:(lia) body_run body_ok ltac:(intros ->;injection E as <- _;congruence)) as bound.
unfold invoice in base_p.
assert (paid : N.of_nat(entry_fee name)+lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price due] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock due]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u post Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok nt) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma rebate_le lower p (s:crepSem.state a F) o st :
crepSem.evaluate(p,s)=(o,st) ->
rebate p<=free_layer lower p s \/ o=Some crepSem.TimeOut.
Proof.
destruct p;try solve[intros;left;apply N.le_0_l|intros;left;apply N.le_refl].
destruct p1;try solve[intros;left;apply N.le_0_l].
destruct p2;try solve[intros;left;apply N.le_0_l].
intro A;cbn [free_layer];unfold sequence_price.
rewrite crepSem.evaluate_eqn in A;cbn [crepSem.evaluate_body] in A;rewrite crepSem.fcl_evaluate in A.
rewrite crepSem.evaluate_eqn in A|-*;cbn [crepSem.evaluate_body] in A|-*.
destruct (crepSem.clock s=?0);[right;injection A;auto|left;apply N.le_refl].
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post, crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower p s + due r post + surplus p post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u post C R cap_ok E ok nt;
try solve [cbn [surplus seg free_layer crep_block_ticks];destruct outcome;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock u));lia];
try solve [cbn [surplus];rewrite N.add_0_r;eapply call_segment; eassumption].
all: cbn [surplus seg free_layer cycles] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn [due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn [due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t post C R cap_ok run ok nt). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof(rebate_le lower _ _ _ _ A)as Disc.
pose proof (IHp1 _ _ _ (seg p2 post) C ltac:(lia) cap_ok A okay ltac:(intros ->;injection E as <- _;congruence)) as left.
destruct o as [o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros [= ->];injection E as <- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as <- <-;cbn [due] in *;destruct Disc;try congruence;lia. }
destruct(ticks_only p1).
all: destruct Disc;[|discriminate]; cbn [due] in left; pose proof (crepSem.evaluate_clock _ _ _ _ A); pose proof (crepSem.evaluate_clock _ _ _ _ E).
all:assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize (IHp2 _ _ _ post cs ltac:(lia) ltac:(lia) E ok nt); replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia; rewrite N.mul_add_distr_l; lia.
- unfold edge_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; rewrite E;
[specialize (IHp1 _ _ _ (post+1) C ltac:(lia) cap_ok E ok nt)|specialize (IHp2 _ _ _ (post+1) C ltac:(lia) cap_ok E ok nt)];
destruct outcome as [[| | | | | | ]|];cbn [due] in *;lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|injection E as <- <-;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock s)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [injection E as <- <-;reflexivity || (cbn [due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st rate C ltac:(lia) ltac:(lia) body body_ok ltac:(intros ->;injection E as <- _;congruence)) as body_bound.
assert (paid : comparison_cost e+free_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest due] in *; try solve [injection E as <- <-;cbn [due];lia].
all: pose proof (small (crepLang.While e p) _ _ _ post cs R ltac:(lia) E ok nt) as more;
cbn [seg] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
- destruct (crepSem.clock s=?0) eqn:Z;injection E as <- <-;cbn [due crep_block_ticks].
+ congruence.
+ apply N.eqb_neq in Z. change (crepSem.clock (crepSem.dec_clock s)) with (crepSem.clock s-1).
replace (crepSem.clock s-(crepSem.clock s-1)) with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (free_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u post C R cap_ok E ok nt; cbn [free_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok nt. specialize (all (N.to_nat(crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok nt). unfold free_steps; lia.
Qed.
End Segments.
End QdNz.

Module QcKx.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QdNz.
Definition guest_entry_grade input mem k := crep_steps (crepLang.Call None (strlit "main") [])
(priced_crep_state (crepSem.set_clock k (guest_crep_initial input mem))).
End QcKx.

Module QdNA.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg (p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q (seg r post)
| crepLang.If e q r => comparison_cost e + N.max (seg q post) (seg r post) + 1
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some (_,None)=>1+(fee name+(post-rate)-rate) | Some (_,Some (_,h))=>3+(fee name+N.max (post-rate) (seg h post)-rate) end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max (cycles q) (cycles r)
| crepLang.While e q => N.max (comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => cycles h
| _=>0 end.
Definition due (r:option(crepSem.result a)) post:N:=match r with None=>post
| Some (crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
seg p 0<=fee name /\ cycles p<=rate.
Definition segment_bound (g : @grader a F) cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s + due r post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower (crepLang.Call k name es) s + due r post <= seg (crepLang.Call k name es) post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [grade_layer]; unfold call_parts; cbn [seg].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ injection E as <- <-;destruct k as [[vs [[eid h]|]]|]; cbn [call_exit_price due];generalize (rate*(crepSem.clock s-crepSem.clock (crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid 0 C loops_p ltac:(lia) body_run body_ok) as bound.
assert (paid : lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price due] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock due]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u post Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post, crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s + due r post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u post C R cap_ok E ok;
try solve [cbn [seg grade_layer crep_block_ticks];destruct outcome;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock u));lia];
try solve [eapply call_segment; eassumption].
all: cbn [seg grade_layer cycles] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn [due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn [due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t post C R cap_ok run ok). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof (IHp1 _ _ _ (seg p2 post) C ltac:(lia) cap_ok A okay) as left.
destruct o as [o|]; [destruct o;injection E as <- <-;cbn [due] in *; lia|]. cbn [due] in left.
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ post cs ltac:(lia) ltac:(lia) E ok). replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ post C ltac:(lia) cap_ok E ok)|specialize (IHp2 _ _ _ post C ltac:(lia) cap_ok E ok)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|injection E as <- <-;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock s)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [injection E as <- <-;reflexivity || (cbn [due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st rate C ltac:(lia) ltac:(lia) body body_ok) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest due] in *; try solve [injection E as <- <-;cbn [due];lia].
all: pose proof (small (crepLang.While e p) _ _ _ post cs R ltac:(lia) E ok) as more;
cbn [seg] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u post C R cap_ok E ok; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok. specialize (all (N.to_nat(crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok). unfold crep_steps; lia.
Qed.
End Segments.
End QdNA.

Module QdNB.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QdNA.
Definition prgs:=List.map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) FrontendCrep.crep.
Definition fee_step r (f:funname->N):=
let m:=alist_to_fmap (List.map(fun p=>(fst p,seg f r (snd p) 0))prgs) in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r (n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r (fees r k) end.
Definition fee28:=fees 28 8.
Definition entry_ok (f:funname->N) (p:funname * crepLang.prog 64):=
andb (N.leb (seg f 28 (snd p) 0) (f(fst p))) (N.leb (cycles f 28 (snd p)) 28).
Lemma checked_table:List.forallb (entry_ok fee28) prgs=true /\ fee28 (strlit "main")<=28.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate28 : table_rate fee28 28 (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP FrontendCrep.crep name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L.
pose proof (proj1 checked_table) as T.
rewrite List.forallb_forall in T.
specialize (T (name,crep_arith.simp_prog body) (List.in_map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) _ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
Theorem guest_entry_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (guest_crep_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> guest_entry_grade input mem k<=28*(k-crepSem.clock u).
Proof.
intros E ok. set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (crep_steps_bound fee28 28 _ rate28 (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)) as B.
assert (C:crepSem.code (priced_crep_state s)=FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold priced_crep_state; cbn [crepSem.code crepSem.set_code]. change (crepSem.code s) with (crepSem.code (guest_crep_initial input mem)).
rewrite guest_crep_code; reflexivity. }
specialize (B C (N.le_0_l _) run ok).
assert (Z:seg fee28 28 (crepLang.Call (a:=64) None (strlit "main") []) 0 = 0).
{ change (0+(fee28 (strlit "main")-28)=0). rewrite N.add_0_l;apply N.sub_0_le;exact (proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QdNB.

Module QdNC.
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
Import Qb1r.
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Definition allowance (b:bool)(r:option(result a)):N:=if b && negb(bad_fun_return r) then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct (_ && _);lia. Qed.
Lemma known_regs (s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N (word_loc a)) p:valid sizes s -> find_code d rr (code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(known_func sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(known_func sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space (t : state a c ffi_t) : set_stack_space (stack_space t) t=t.
Proof. destruct t; reflexivity. Qed.
Lemma related_clock i s t : state_rel i s t -> clock t=clock s.
Proof. intros (cd & _ & -> & _); reflexivity. Qed.
Ltac raw_bound :=
try solve [apply N.le_0_l];
try match goal with H:2*_<=_+allowance true ?r|-_=>pose proof(allowance_cap true r)end;
try match goal with H:2*_<=_+allowance (negb ?d) ?r|-_=>pose proof(allowance_cap (negb d) r)end;
try match goal with H:2*_<=_+allowance ?z NONE|-_=>replace(allowance z NONE)with 0 in H by (destruct z;reflexivity)end;
repeat match goal with H : state_rel ?i ?u ?v |- _ =>
let X:=fresh in pose proof (related_clock i u v H) as X; clear H end;
repeat match goal with H:evaluate (_,?u)=(_,?v) |- _ =>
let X:=fresh in pose proof (evaluate_clock _ _ _ _ H) as X; clear H end;
unfold dec_clock,empty_env in *; stk_fields; cbn [clock set_code set_clock set_stack_space set_var set_regs] in *; lia.
Definition raw_post (b:bool) (i : spt N) (r : option (result a)) (s1 t : state a c ffi_t) (q : prog a) : Prop :=
exists ck t1 k1,
2*ck<=clock t-clock s1+allowance b r /\ state_rel i s1 t1 /\
evaluate (q, set_clock (clock t + ck) t) = (r, set_stack_space k1 t1) /\
(r <> SOME TimeOut /\ r <> SOME (Halt (Word (n2w 2))) -> k1 = stack_space t1).

Lemma simple_price b i (p : prog a) s t r s1 :
simple p = true -> evaluate (p, s) = (r, s1) -> state_rel i s t -> raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct (state_rel_inv _ _ _ Hr) as (c0 & -> & Hr').
destruct (evaluate_simple_set_code p s r s1 c0 Hs He) as [Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r, set_clock_clock, E. f_equal.
- intros _; reflexivity.
Qed.
Lemma same_code_price b i (q : prog a) s s1 c0 r :
state_rel i s (set_code c0 s) -> code s1 = code s ->
evaluate (q, set_code c0 s) = (r, set_code c0 s1) ->
raw_post b i r s1 (set_code c0 s) q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r, set_clock_clock, E. reflexivity.
- intros _; reflexivity.
Qed.
Theorem raw_simulation : forall (x : prog a * state a c ffi_t) t i r s1,
evaluate x = (r, s1) -> r <> SOME Error -> state_rel i (snd x) t -> forall b, valid sizes (snd x) -> legal sizes b (fst x)=true ->
raw_post b i r s1 t (comp_top i (fst x)) /\ raw_post b i r s1 t (comp i (fst x)).
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Hrel b V Legal; cbn [fst snd] in *.
destruct (simple p) eqn:Hs.
{ destruct (simple_comp i p Hs) as [E1 E2]; rewrite E1, E2; split; eapply simple_price; eauto. }
destruct p; try discriminate Hs; cbn [legal] in Legal.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct o as [[rh [lr [l1 l2]]]|].
2: {  
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (Call NONE s0 o0)) by (split; exact G).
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
destruct (IH _ Hlt _ i' res s' Ev Hr Hd true V (known_regs s _ _ _ V Ef)) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', Eh, clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate, E, Eb. reflexivity. }
set (h' := match o0 with None => None | Some (p2, (k1, k2)) => Some (comp i p2, (k1, k2)) end).
enough (G : raw_post b i r s1 (set_code cd s) (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h'))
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
destruct (IH _ Hlt _ i' res s2 Ev Hres Hd true V (known_regs s _ _ _ V Ef)) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
cbn [fst FST] in E; autorewrite with stkcode in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (O2 : state_ok i (code s2))
by (apply (state_ok_mono _ (code (dec_clock (set_var lr (Loc l1 l2) s)))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))]).
assert (R' : state_rel i s2 t1) by (apply (state_rel_reindex i'); [exact R|exact O2]).
 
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
+  
destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (rh, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s)) by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr R' b (valid_run sizes _ _ _ _ Ev V) (proj1 (andb_prop _ _ Legal))) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Result x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3, Ex. exact E2.
+  
subst h'. destruct o0 as [[h [k1' k2']]|]; cbn beta iota in He |- *.
* destruct (bool_decide (x = Loc k1' k2')) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (h, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 (Some (h, (k1', k2'))), s))
by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr R' b (valid_run sizes _ _ _ _ Ev V) (proj2 (andb_prop _ _ Legal))) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Exception x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3. cbn beta iota. rewrite Ex. exact E2.
* injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+   injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+   injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+   injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
-  
pose proof (andb_prop _ _ (proj2(andb_prop _ _ Legal)))as [LeftP RightP].
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p1, s)) as [res s'] eqn:Ev.
assert (Hlt1 : eval_lt (p1, s) (Seq p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (GA : raw_post b i r s1 (set_code cd s) (Seq (comp i p1) (comp i p2))).
{ destruct res as [res0|].
- injection He as <- <-.
destruct (IH _ Hlt1 _ i _ _ Ev Hr Hr' b V LeftP) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1; split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn [FST fst] in E. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E. reflexivity.
- destruct (IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate) Hr' b V LeftP) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
cbn [FST fst] in E; rewrite with_stack_space in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (Hlt2 : eval_lt (p2, s') (Seq p1 p2, s)).
{ destruct (N.eq_dec (clock s') (clock s)) as [Ec|Ec];
[right; split; [exact Ec|cbn [psize fst]; lia]|left; cbn [snd]; lia]. }
destruct (IH _ Hlt2 _ i r s1 He Hr R b (valid_run sizes _ _ _ _ Ev V) RightP) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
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
 
rewrite evaluate_eqn in Ev; cbn [evaluate_body] in Ev.
destruct (use_stack s) eqn:Eus; cbn [negb] in Ev; [|injection Ev as <- <-; injection He as <- <-; congruence].
destruct (LENGTH (stack s) <? stack_space s + k) eqn:Elen;
[injection Ev as <- <-; injection He as <- <-; congruence|].
injection Ev as <- <-. apply N.ltb_ge in Elen.
 
rewrite evaluate_eqn in He; cbn [evaluate_body find_code] in He.
change (code (set_stack_space (stack_space s + k) s)) with (code s) in He.
rewrite Eq, (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl) in He. cbn [negb] in He.
change (clock (set_stack_space (stack_space s + k) s)) with (clock s) in He.
set (s'' := set_stack_space (stack_space s + k) s) in He.
assert (Hcd : forall X : state a c ffi_t, code X = cd -> sptree.lookup dest (code X) = SOME (Seq (StackAlloc l) (comp i' q)))
by (intros X ->; exact Eq').
destruct (clock s =? 0) eqn:Ez.
{  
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
{  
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
pose proof(proj1 V _ _ Eq)as Safe.
unfold checked_func in Safe;cbn [legal] in Safe.
assert(BodyOk:legal sizes (negb(receives dest)) q=true).
{ destruct(receives dest);cbn in Safe|-*;repeat rewrite Bool.andb_true_iff in Safe;tauto. }
destruct (IH _ Hlt3 _ i' res2 s4 Eq3 Hr Hd3 (negb (receives dest)) V BodyOk) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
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
assert(Ad:allowance b res2=1 /\ allowance (negb(receives dest)) res2=0).
{ pose proof(proj1(andb_prop _ _ Legal))as Edge;unfold edge_ok in Edge.
cbn [dest_case] in Edge.
destruct(lookup dest sizes)as[sz|]eqn:Sz;[|discriminate].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as[[Z _] _];apply N.eqb_eq in Z;subst sz.
rewrite N.leb_gt in * || idtac.
destruct(l<=?k) eqn:Lt;[apply N.leb_le in Lt;lia|].
destruct b,(receives dest);try discriminate Edge;unfold allowance;rewrite Eb;auto. }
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
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm r0 s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
cbn [comp_top comp].
destruct (wordSem.word_cmp c0 x y) as [[|]|] eqn:Ec; [| |injection He as <- <-; congruence];
[assert (Hlt : eval_lt (p1, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)
|assert (Hlt : eval_lt (p2, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)];
(destruct (IH _ Hlt (set_code cd s) i r s1 He Hr Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto)) as [_ (ck & t1 & k1 & Bk1 & R & E & K)];
enough (G : raw_post b i r s1 (set_code cd s) (If c0 n r0 (comp i p1) (comp i p2))) by (split; exact G);
exists ck, t1, k1; split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn; cbn [evaluate_body];
rewrite get_var_set_clock, get_var_imm_set_clock, get_var_set_code, get_var_imm_set_code, Ex, Ey, Ec;
exact E).
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (Loop (comp i p))) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p, s)) as [res s'] eqn:Ev.
assert (Hlt : eval_lt (p, s) (Loop p, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (Hres : res <> SOME Error) by (intros ->; cbn in He; injection He as <- <-; congruence).
destruct (IH _ Hlt _ i res s' Ev Hres Hr' b V Legal) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
cbn [fst FST] in E.
assert(Ax:allowance b (exit_loop res)=allowance b res).
{ destruct res as[[| |n| | | | |]|];try reflexivity;cbn [exit_loop];destruct(n=?0);reflexivity. }
destruct (cont_loop res) eqn:Ecl.
2: { injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl; reflexivity.
- intros [H1 H2]; apply K; split; intros ->; [apply H1|apply H2]; reflexivity. }
assert(NoPay:allowance b res=0)by(destruct(cont_loop_IMP res Ecl)as[->| ->];destruct b;reflexivity).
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
destruct (IH _ Hlt2 _ i r s1 He Hr Hd b (valid_run sizes _ _ _ _ Ev V) Legal) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2; unfold STOP in E2; cbn [comp] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : res <> SOME TimeOut) by (destruct (cont_loop_IMP res Ecl) as [->| ->]; discriminate).
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3, Ecl, clock_set_clock'.
assert (Hc1 : clock t1 = clock s') by (subst t1; reflexivity).
replace (clock t1 + ck2 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. unfold STOP; exact E2.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (JumpLower n n0 n1)) by (split; exact G).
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
destruct (IH _ Hlt _ i' res s' Ev Hr Hd true V (known_func sizes s _ _ V El)) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite ?get_var_set_clock, Ex, Ey, Ec.
cbn [find_code]; rewrite El', clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (StoreConsts n n0 o)) by (split; exact G).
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
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (LocValue n n0 n1)) by (split; exact G).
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
-   discriminate Legal.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (RawCall n)) by (split; exact G).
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
destruct (IH _ Hlt _ i' res s' Ev Hr Hd true V (proj2(andb_prop _ _ (proj2(andb_prop _ _ (known_func sizes s _ _ V El)))))) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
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
valid (collect_info ds LN) s ->
evaluate (Call None (inl start) None,set_clock k s)=(r,u) -> r<>Some Error ->
exists fuel v, 2*fuel<=3*k /\
evaluate (Call None (inl start) None,set_clock fuel (set_code (fromAList (compile ds)) s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc V E Hr.
set (i := collect_info ds LN).
assert (Hrel : state_rel i (set_clock k s) (set_clock k (set_code (fromAList (compile ds)) s))).
{ exists (fromAList (compile ds)). split; [|split; [reflexivity|split]].
- change (code (set_clock k s)) with (code s); rewrite Hc; apply domain_fromAList_compile.
- change (code (set_clock k s)) with (code s); rewrite Hc; apply state_ok_collect_info; exact HD.
- change (code (set_clock k s)) with (code s); rewrite Hc. intros n b Hn.
exists i; split; [apply state_ok_collect_info; exact HD|].
rewrite sptree.lookup_fromAList in Hn |- *. unfold compile; fold i.
rewrite ALOOKUP_MAP; cbv beta; rewrite Hn; reflexivity. }
destruct (raw_simulation i (Call NONE (inl start) NONE,set_clock k s) _ i r u E Hr Hrel false V eq_refl)
as [(ck & t1 & k1 & B & R & run & _) _].
exists (k+ck),(set_stack_space k1 t1). change (2*ck<=k-clock u+0) in B. split; [lia|].
split; [exact run|]. destruct R as (cd & _ & -> & _); reflexivity.
Qed.
End QdNC.

Module Qc8z.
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

Definition ds:=snd(snd(snd Stack.stackResult)).
Definition idx:=collect_info ds LN.
Import Qb1r.
Definition approved:=List.forallb (fun t=>checked_func idx (fst t) (snd t)) ds.
Eval vm_compute in List.map fst (List.filter (fun t=>negb(checked_func idx (fst t) (snd t)))ds).
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
End Qc8z.

Module QdND.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.
 
Import QbmB Qb8L Qb8M.
Theorem stack_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=2*n+10 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as (k & r & u & bound & run & answer & obs).
change (wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k allocated)=(r,u)) in run.
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (safe _ _ _ run) as (mx & depth & fits).
destruct (Qb8M.priced_entry ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
optimized_valid eq_refl (conj run (conj ok (comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (extra<=k+10) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.


Theorem guest_half_entry {c} (t : stackSem.state 64 c HostMemory) k r u :
stackSem.code t=fromAList (snd (snd (snd Stack.stackResult))) ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->
exists fuel v, 2*fuel<=3*k /\ stackSem.evaluate (stackLang.Call None (inl first_name) None,
stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok. rewrite <- RawCalls.rawCalls_eq.
eapply QdNC.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof Qc8z.approved_ok as G.
unfold Qc8z.approved in G;rewrite List.forallb_forall in G.
exact (G (d,p) H).
Qed.
Theorem raw_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=3*n+15 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList RawCalls.rawCalls) t))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct (stack_run_word ac regs lens w t out events n rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (guest_half_entry t k _ u codeT Empty run ok) as (fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList WordPipeline.optimized) w in
stackSem.code t=fromAList (snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code (fromAList RawCalls.rawCalls) t in
stack_allocProof.CI rest conf raw -> (forall i, fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=3*n+15 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stack_allocProof.tr rest gcfn conf (stackSem.regs raw) raw))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct (raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)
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
exists fuel wr v, fuel<=3*n+15+1 /\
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
End QdND.

Module QdNE.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.


 
Import Qb5R Qb5S QceF Qboa QdND.
Theorem word_renamed_runs : forall n,word_inputs n -> renamed_run_budget (3*n+15+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize (cost input gas out events src covered ms R).
set (w:=unoptimized_word_start input ms).
assert (restored:wordSem.set_code (fromAList WordPipeline.optimized) w=compiled_word_start input ms) by reflexivity.
pose proof cost as witness. destruct witness as (k & r & u & bound & E & outcome & trace).
assert (safe:wordSem.word_lang_safe_for_space (compiled_word_start input ms) bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert (goal:exists fuel wr v, fuel<=3*n+15+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v)).
2:{ destruct goal as (fuel & wr & v & B & E1 & O & _);exists fuel;split;[exact B|exists wr,v;exact (conj E1 O)]. }
apply (renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs [] w
(named_start input ms) out events n).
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
- rewrite restored. exact cost.
Qed.
End QdNE.

Module QcKy.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.

Import QbmB QbtA Qb5Q QcD2.

 
Lemma loop_budget_at_clock input mem target_mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists fuel r u, fuel<=29*SUC cap /\
loopSem.evaluate (loopLang.Call None (Some first_name) [] None,guest_loop_initial input mem fuel target_mem)=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros M T price src.
destruct (crep_run_at_clock input mem out events cap M price src) as (q & v & E & O & _).
assert (ok:q<>Some crepSem.Error) by (intros ->; exact O).
pose proof (QdNB.guest_entry_grade_bound _ _ _ _ _ E ok) as grade.
destruct (loop_run_at_clock input mem target_mem out events cap M T price src)
as (extra & r & u & bound & run & outcome & trace).
exists (SUC cap+extra),r,u. split; [clear -bound grade; cbn zeta in *; lia|auto].
Qed.

Theorem word_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists k r u, k<=29*SUC cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k w)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct (loop_budget_at_clock input mem _ out events cap M T price src) as (k & r & u & B & E & O & obs).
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

Theorem optimized_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (guest_loop_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
exists k r u, k<=29*SUC cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k (wordSem.set_code (fromAList WordPipeline.optimized) w))=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct (word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)
as (k & r & u & budget & run & answer & events_ok).
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)
as (v & compiled & clk & trace & depth).
exists k,r,v; split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.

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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.



Import Qb5R Qb5S QceF QbtA.

 
Definition covered_clock C : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> input_clock_budget input out C.

Theorem clock_word_inputs C : covered_clock C -> word_inputs (29*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize (cost input gas out events src covered).
set (w:=unoptimized_word_start input ms).
assert (ret:lookup 0 (wordSem.locals w)=Some (Loc 1 0)).
{ change (lookup 0 (insert 0 (@Loc 64 1 0) LN)=Some(Loc 1 0));rewrite lookup_insert; destruct (decide (0=0));congruence. }
assert (gc:word_simpProof.gc_fun_const_ok (wordSem.gc_fun w)).
{ change (@word_simpProof.gc_fun_const_ok 64 (word_gcFunctions.word_gc_fun guest_data_conf));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert (restored:wordSem.set_code (fromAList WordPipeline.optimized) w=compiled_word_start input ms) by reflexivity.
rewrite <- restored. exact (optimized_run_at_clock input installed_pan_memory w out events C installed_pan_agreement
(installed_memory_relation input ms R) (installed_loop_relation input ms R) ret eq_refl eq_refl gc cost src).
Qed.

Import QdNE.
End QcKy.

Module Qc8A.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbtA Qb5Q.
Import QctU Qc8k Qct2 QbfY QbrR QcKx.
Lemma simplified_billed: billed(FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=
FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap charged_guest).
Proof.
apply fmap_ext;intro f;unfold billed,charged_guest;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn [ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n (crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn [cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change (Some(ns,cticks (entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks (entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem loop_run_at_clock input mem target_mem out events cap (base:N) :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem (crepSem.memaddrs (guest_crep_initial input mem)) ->
input_clock_budget input out cap -> sourceBehaviour input=Terminate out events ->
let k:=SUC cap in
exists ck r u, ck<=guest_entry_grade input mem k /\
evaluate (loopLang.Call None (Some first_name) [] None,set_clock (k+ck) (metered_initial input mem base target_mem))=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct (crep_run_at_clock input mem out events cap source_mem priced src) as (r & u & E & O & obs).
assert (ok : r<>Some crepSem.Error) by (intros ->; exact O).
set (s:=crepSem.set_clock k (guest_crep_initial input mem)) in *.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],s)=(r,u)) in E.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as simp.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in simp.
set (t:=set_clock k (metered_initial input mem base target_mem)).
assert (R : rels (priced_crep_state s) t guest_loop_context LN).
{ split; [repeat split; reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad; discriminate|].
split.
- change (crep_to_loopProof.code_rel guest_loop_context (billed(FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(guest_crep_initial input mem)))) (fromAList charged_loops)).
rewrite guest_crep_code,simplified_billed;exact charged_code.
- split; [intros x y z m [bad _]; discriminate|]. split; [intros x y bad; discriminate|].
split; [intros x bad; contradiction|intros x y bad; discriminate]. }
destruct (crep_steps_sound _ _ r _ t _ _ simp ok R) as (ck & final & B & run & S & rest).
cbn [compile compile_exps] in run. match type of run with context [gen_temps ?x ?y] => change (gen_temps x y) with (@nil N) in run end.
cbn [MAP2 app nested_seq] in run; rewrite evaluate_Seq_Skip,entry_label in run.
exists ck,(nc_res r),final; split; [exact B|]. split.
{ assert(reset:forall (z:loopSem.state 64 HostMemory) j m,set_clock(clock(set_clock j z)+m)(set_clock j z)=set_clock(j+m)z)by reflexivity.
unfold t in run;rewrite reset in run. exact run. }
split; [destruct r as [[]|]; exact O|].
rewrite obs. apply f_equal. apply S.
Qed.

Import Qbj0 Qb1s QcKy.
End Qc8A.

Module QdNF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QaM1.
 
Local Opaque item_cost.
Lemma scalar_item_decl:decl_of (strlit "hdr_uint_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_hdr_uint_field) (Comb [One;One]).
Proof. look_up. Qed.
Theorem scalar_item_ok F:@spec_ok F (strlit "hdr_uint_field") (scalar_field (item_cost+3000) 2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _ (item_specs_ok F) scalar_item_decl eq_refl);intros vs w kx kr Sh (Hx & Hr).
destruct vs as [|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_hdr_uint_field,item_specs;cbn [function_body body].
iwalk;kinds;unfold after in *;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "hdr_uint_field",scalar_field (item_cost+3000) 2500);(strlit "u256_from_be",priced from_be_steps (fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply from_be_spec|apply specs_nil]]. Qed.
Theorem wide_work F:@fine_budget F statement_steps (function_body guestFn_hdr_u256_field) field_cost.
Proof.
refine(goes_budget F scalar_specs 60 _ (List.map strlit ["arr";"i";"maxb"]) _ (scalar_specs_ok F) _).
intros vs w L;destruct vs as [|a0 [|i0 [|c0 [|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k) by(intros z H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=field_cost) with (fun (_:env) (_:world)=>kx).
change (fun (_:panSem.v 64) (_:world) (k:N)=>k<=field_cost) with (fun (_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as [[a]|?|? ?];destruct i0 as [[i]|?|? ?];destruct c0 as [[c]|?|? ?].
all:unfold guestFn_hdr_u256_field,scalar_specs;cbn [function_body body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower (n2w 32) ?n then _ else _)=n2w 0 |- _=>apply word_test_not in H;cbn [word_cmp] in H;rewrite lower_iff in H;apply N.ltb_ge in H;change (w2n (n2w 32:word 64)) with 32 in H end.
all:cbn [from_be_steps] in *;unfold after,field_cost in *;apply Hx;lia.
Qed.
Theorem word_work F:@fine_budget F statement_steps (function_body guestFn_hdr_word_field) field_cost.
Proof.
refine(goes_budget F scalar_specs 60 _ (List.map strlit ["arr";"i"]) _ (scalar_specs_ok F) _).
intros vs w L;destruct vs as [|a0 [|i0 [|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k) by(intros z H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=field_cost) with (fun (_:env) (_:world)=>kx).
change (fun (_:panSem.v 64) (_:world) (k:N)=>k<=field_cost) with (fun (_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as [[a]|?|? ?];destruct i0 as [[i]|?|? ?].
all:unfold guestFn_hdr_word_field,scalar_specs;cbn [function_body body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in *;apply Hx;lia].
all:match goal with H:(if word_cmp Lower (n2w 8) ?n then _ else _)=n2w 0 |- _=>apply word_test_not in H;cbn [word_cmp] in H;rewrite lower_iff in H;apply N.ltb_ge in H;change (w2n (n2w 8:word 64)) with 8 in H;
rewrite <-(n2w_w2n n);set(len8:=w2n n) in *;clearbody len8;rename H into M8 end.
all:match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_with l (strlit "j") (strlit "v") len8 60 4000)) end;
[exists 0;eexists;split;[lia|split;[reflexivity|unfold after in *;lia]]|].
all:intros l' u b (j & x & Lj & -> & Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in *;apply Hx;lia|reduce;split;intro G];
[apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in *;apply Hx;lia].
all:exists (j+1);eexists;split;[lia|split;[rewrite (plus_one j);reflexivity|unfold after in *;lia]].
Qed.
End QdNF.

Module QbVa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH Qain QasI QbjX QaUj.
Import QbaL.
Import Qbaz QaFf Qgw Qxh QauA QH7 Q65 QaXf Qai5 Qahu QIx QJ QvT.
Import Qbmo Qatk QLI QbcC QbaS QbQ Qba Qa6E QaM Qbl Qbr0 Qbef Qbeg Qa7L Q0T Qtv QaIv QaYI Qat Qfn Qfz QaNZ QaVk QaYJ QdD QrC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

 
Import QbB3 Qa7A QdNF.
Lemma header_word_decl:decl_of (strlit "hdr_word_field") [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_hdr_word_field) One.
Proof. look_up. Qed.
Lemma header_wide_decl:decl_of (strlit "hdr_u256_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_hdr_u256_field) quad.
Proof. look_up. Qed.
Definition small_table:=lower_price (header_table |+ (strlit "hdr_word_field",field_cost) |+ (strlit "hdr_u256_field",field_cost)) (strlit "decode_header").
Lemma small_table_sound F:@normal_env F (normal_lookup small_table).
Proof.
unfold small_table;apply lower_price_sound.
exact(put_body_bound _ _ _ _ _ _ (put_body_bound _ _ _ _ _ _ (header_table_sound F) header_word_decl (word_work F)) header_wide_decl (wide_work F)).
Qed.
Definition step_price:N:=Eval vm_compute in match normal_quote (normal_lookup small_table) header_step with Some n=>n|None=>0 end.
Print step_price.
Lemma step_quoted F:@fine_budget F statement_steps header_step step_price.
Proof. refine(normal_quote_sound _ (small_table_sound F) _ _ _);vm_compute;reflexivity. Qed.
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(header_loop_price header_step step_price 256+links_grade)).
Lemma parse_work {F}(s:state 64 F)n:mapped s ->has_word s(strlit "n")(n2w n) ->n<=256 ->Qfz.work_at s header_loop_setup parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply fine_decl_at;[|exact E|exact Nt|exact W];intros v V;injection V as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:has_word en(strlit "n")(n2w n)) by(apply bind_other;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(seq_work_after first_header_loop header_links en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite first_header_shape in Run,Work;destruct header_step_counters as(Inc & Stay & _).
eapply N.le_trans;[exact(counted_header_work _ _ Inc Stay (step_quoted F)
en z 0 n out j M (bind_same _ _ _) Nen ltac:(lia) Cap Run Good Work)|].
unfold header_loop_price;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(links_work z n (mapped_preserved _ en _ _ Pass M));[|exact Cap].
unfold has_word;rewrite(QaM.framed_sound (strlit "n") first_header_loop eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(small_header_price header_cap_guard+alloc_header_grade(strlit "hs")8 header_hash_binding(alloc_header_grade(strlit "hashes")32 header_loop_setup parse_grade)).
Theorem headers_work F:@fine_budget F statement_steps headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq header_cap_guard header_hs_binding) in E,W.
refine(seq_work_after header_cap_guard header_hs_binding s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@small_budget F header_cap_guard (small_header_price header_cap_guard) eq_refl s r t k M).
- intros u G;destruct(header_cap_normal _ _ G) as(n & -> & N & Cap).
apply(priced_header_alloc _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(priced_header_alloc _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.

Definition headers_price:=Eval vm_compute in headers_grade.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Print headers_price.
End QbVa.

Module QdNG.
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
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qkv QdD.
Definition compare_limit:=1+window_budget 1.
Theorem compare_budget {F}:@fine_budget F statement_steps (function_body guestFn_htab_first_diff) (11+229*compare_limit).
Proof.
intros s r t k M E Ok Work.
replace (11+229*compare_limit) with (2+(9+229*compare_limit)) by lia.
eapply (fine_decl_at (strlit "i") One (Const(n2w 0)) _ s t r k (9+229*compare_limit));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as <-.
set (st:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
replace (9+229*compare_limit) with (1+((4+229*compare_limit)+4)) by lia.
refine ((seq_after_work st (While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (4+229*compare_limit) 4 _ _) o u h Run Good H).
- intros res fin total Loop Nt W.
set (rank:=fun p:state 64 F=>1+read_rank p 1).
assert(B:total<=4+229*rank st).
{ refine (ranked_fine_work statement_steps diff_guard diff_body (fun p n=>mapped p /\ n=rank p) 225 _ (rank st) st res fin (conj M eq_refl) Loop Nt total W).
intros p n v out mid (Map & ->) Guard Nz Cl Body GoodBody.
split.
* intros j J;exact (from_ticks_sound _ 8 _ (eq_refl:from_ticks diff_body 8=Some 225) (terminating_of_mapped _ _ diff_byte_budget) (dec_clock p) _ _ _ Map Body GoodBody J).
* destruct out as [oo|];[destruct oo|];try solve [unfold rank;lia].
all: destruct (diff_byte_progress (dec_clock p) _ _ (proj2 Map) Body ltac:(auto)) as [_ Less];
exists (rank mid);split;[unfold rank;apply N.add_lt_mono_l;exact Less|split;[exact(mapped_preserved _ _ _ _ Body Map)|reflexivity]].
}
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,compare_limit;apply N.add_le_mono_l;unfold read_rank,window_budget.
destruct (eval st read_address) as [[[w]|xs|nm xs]|];try lia. unfold arena_rank;rewrite !N.div_1_r;lia.
- intros mid _ res fin val _ _ Ret;rewrite QgH.source_work_unfold in Ret;now injection Ret as <-.
Qed.
End QdNG.

Module QcKz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH Qain QasI QbjX QaUj.
Import QbaL.
Import Qbaz QaFf Qgw Qxh QauA QH7 Q65 QaXf Qai5 Qahu QIx QJ QvT.
Import Qbmo Qatk QLI QbcC QbaS QbQ Qba Qa6E QaM Qbl Qbr0 Qbef Qbeg Qa7L Q0T Qtv QaIv QaYI Qat Qfn Qfz QaNZ QaVk QaYJ QdD QrC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QbB3 Q4E QbKF QdNG.
Definition setters:=List.fold_left lower_price (List.map strlit ["htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"])
(header_table |+ (strlit "memcpy",QbKF.copy) |+ (strlit "htab_first_diff",11+229*compare_limit)).
Lemma setters_ok F:@normal_env F (normal_lookup setters).
Proof.
assert(C:decl_of (strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (function_body guestFn_memcpy) One) by look_up.
assert(D:decl_of (strlit "htab_first_diff") [(strlit "a",One);(strlit "b",One);(strlit "key_len",One)] (function_body guestFn_htab_first_diff) One) by look_up.
unfold setters;apply lower_prices_sound.
exact(put_body_bound _ _ _ _ _ _ (put_body_bound _ _ _ _ _ _ (header_table_sound F) C (copy_bound F _ _ _ C)) D compare_budget).
Qed.
Definition setter_quote:=normal_quote_using insert_walk_extra (normal_lookup setters) (function_body guestFn_htab_set).
Definition setter_price:=Eval vm_compute in match setter_quote with Some v=>v|None=>0 end.
Print setter_price.
Lemma setter_ok F:@fine_budget F statement_steps (function_body guestFn_htab_set) setter_price.
Proof.
refine(normal_quote_using_sound _ _ (setters_ok F) _ _ insert_walk_checked _).
vm_compute;reflexivity.
Qed.
End QcKz.

Module QbVb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH Qain QasI QbjX QaUj.
Import QbaL.
Import Qbaz QaFf Qgw Qxh QauA QH7 Q65 QaXf Qai5 Qahu QIx QJ QvT.
Import Qbmo Qatk QLI QbcC QbaS QbQ Qba Qa6E QaM Qbl Qbr0 Qbef Qbeg Qa7L Q0T Qtv QaIv QaYI Qat Qfn Qfz QaNZ QaVk QaYJ QdD QrC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QbB3 QcKz.
Definition row_env f:=if bool_decide(f=strlit "htab_set") then Some setter_price else
if bool_decide(f=strlit "keccak256") then Some sharp_most else None.
Lemma row_env_ok F:@normal_env F row_env.
Proof.
intros f ps p sh n D;unfold row_env.
destruct(bool_decide _) eqn:B.
{ apply bool_decide_spec in B;subst f;intros [= <-].
assert(S:decl_of (strlit "htab_set") [(strlit "t",One);(strlit "key",One);(strlit "value",One)] (function_body guestFn_htab_set) One) by look_up.
rewrite S in D;injection D as _ <- _;exact(setter_ok F). }
destruct(bool_decide (f=strlit "keccak256")) eqn:A;[|intros Bad;discriminate Bad].
apply bool_decide_spec in A;subst f;intros [= <-];rewrite keccak_known in D;injection D as _ <- _;exact(keccak_work F).
Qed.
Definition row_price:=Eval vm_compute in match normal_quote row_env (snd database_rows) with Some n=>n|None=>0 end.
Lemma row_work F:@fine_budget F statement_steps (snd database_rows) row_price.
Proof. refine(normal_quote_sound _ (row_env_ok F) _ _ _);vm_compute;reflexivity. Qed.
Definition rows_extra (g:exp 64)(b:prog 64):=
match g with Cmp _ (Var Local k) _ =>Some(if bool_decide(k=strlit "cap") then doubling_work
else (statement_steps(While g b)+row_price)*window_budget 16)|_=>None end.
Definition database_quote:=normal_quote_using rows_extra rows_env (function_body guestFn_nodedb_build).
Definition database_price:N:=Eval vm_compute in match database_quote with Some v=>v|None=>0 end.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_work F:let g:=fst database_rows in let b:=snd database_rows in
@fine_budget F statement_steps (While g b) (statement_steps(While g b)+(statement_steps(While g b)+row_price)*window_budget 16).
Proof.
apply(indexed_row_window _ _ (strlit "slice_arr")(strlit "i")16 1 false row_price);
[apply database_reads_descriptor|reflexivity|reflexivity|split;reflexivity || discriminate|exact(row_work F)].
Qed.
Lemma database_from F n:database_quote=Some n ->@fine_budget F statement_steps (function_body guestFn_nodedb_build) n.
Proof.
intro Q;refine(@normal_quote_using_sound F rows_extra rows_env (rows_env_sound F) _ n _ Q).
unfold function_body;cbn [guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@database_doubling_work F s r t k M E Nt W) as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@fine_budget F statement_steps (function_body guestFn_nodedb_build) database_price.
Proof. exact(database_from F _ database_checked). Qed.

Print database_price.
End QbVb.

Module QdNH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH Qain QasI QbjX QaUj.
Import QbaL.
Import Qbaz QaFf Qgw Qxh QauA QH7 Q65 QaXf Qai5 Qahu QIx QJ QvT.
Import Qbmo Qatk QLI QbcC QbaS QbQ Qba Qa6E QaM Qbl Qbr0 Qbef Qbeg Qa7L Q0T Qtv QaIv QaYI Qat Qfn Qfz QaNZ QaVk QaYJ QdD QrC.
Import Qaza QbB3 QaM1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QbaA.
Import Qx3 Qq6 Qrg Qvt QEz QBM QbFN.
Import QbB9.


Definition fast_static f:=if bool_decide(f=strlit "validate_headers") then Some QbVa.headers_price else if bool_decide(f=strlit "header_hash") then normal_lookup header_table f else if bool_decide(f=strlit "nodedb_build") then Some QbVb.database_price else blob_static f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") then Some vh else
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f]) else option_map static_cost (fast_static f).
Definition fast_pending vh si ph eb (f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes") then vh else pending_price si ph eb f.
 
Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+QbVa.headers_price-2*QbB3.database_price+2*QbVb.database_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open (function_body guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit ["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:quoted_by (fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:V,(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,fast_pending,pending_price;cbn [fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:normal_quote (fast_phase_prices vh si ph eb) (function_body guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (fast_phase_agree vh si ph eb) _ _ fast_attempt_structure) as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F:@normal_env F fast_static.
Proof.
intros f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(QbVa.headers_work F)as H;rewrite QbVa.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(header_table_sound F _ _ _ _ _ D).
- destruct(bool_decide(f=strlit "nodedb_build")) eqn:G.
{ apply bool_decide_spec in G;subst f;intros [= <-];rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;exact(QbVb.database_work F). }
exact(blob_static_sound F _ _ _ _ _ D).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root (start:state 64 F) vh si ph eb:
reached_budget root start versioned_program vh ->
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(reached_quote_sound root start _ (fast_phase_prices vh si ph eb) _ _ _ (default_loops _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
intros Price;apply everywhere_reached;exact(fast_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem fast_attempt_phase vh:covered_budget versioned_program vh ->phase_ok Attempt (fast_attempt_rest+vh).
Proof. intro V;refine(covered_map _ _ _ (covered_both _ _ covered_setup V));intros input ctxt s0 k (_ & Vh);cbv zeta;intros a b c A B C;exact(fast_reached_attempt _ _ vh a b c Vh A B C). Qed.
End QdNH.

Module QdNI.
Import QaIB.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa6r Qgz.
Import QbO2 QcE Qhx QaM QdV QcM QaF QaN.
Local Abbreviation row:=Qapg.bloom_log_row.
Local Abbreviation rows:=Qapg.bloom_rows.

Import Qb7U Q0T Qfz QD9 QKx Q0H Qaza QboW QtR.
Import QbFS Qc6v QcsK.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->block_bloom_layout s logs(receipt_source front out) ->
log_count_at s logs<=31457280 ->
Qfz.work_at s (function_body guestFn_logs_bloom) 41000000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=41000000000000000000000-2000000).
assert(Q:Qfz.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply seq_work_after;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Lu:has_word u(strlit "logs")logs)by(unfold has_word;rewrite L;exact Logs).
assert(Layout:block_bloom_layout u logs(receipt_source front out)).
{ refine(block_bloom_layout_frame s u _ _ Data _);intros a (_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:log_count_at u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_ & (_ & [Lo|Lo]) & _);apply Keep;[left;exact Lo|right;lia]. }
unfold log_count_at,QbE.load_table in Count|-*;rewrite Q;exact Count. }
apply declaration_work_sound;intros n Nv p Pv i [= <-].
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
change(p=ValWord(log_data_at u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(log_data_at u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs (log_count_at u logs)(log_count_at u logs)).
{ assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Su:keccak_scratch_layout u st pad front)by(unfold keccak_scratch_layout;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold log_count_at;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(seq_work_after rows (panLang.Return(Const(n2w 0))) head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(statement_steps rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (Q r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdNI.

Module QbKM.
Import Q9o.
Import QWM QBL.
Import QUA.
Import Qac.
Import QvG.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbj Qcx QBL Qby Qd0 Qas Qup QT Qah Qcg Qbn Qaa2 QQ Qacm Qaf QJ Qu7 Qhz QG Qavh Qaz QpS QqS Qpm Qok Q7k Qgo.
Import QWt.
Import QXz Qauu Ql2 QlV Qnt Qad.
Import QTb QaX QWM.
Import QaEz Q9d Qaw Qae Qse Qagq Qsg.
Import QK1 QT6 QTn QTU Qr9 Qj1 Qlg QM1 QMk QPt Q2j QD7 QqE QF1.
Import Qa3 QIp Qa2 QtZ QNE QN QKa Qamk QaJ QbV QbL.
Import Qad8 QU8 QxV Qtp Qtd Qth Q2i Qdq QdI QaQ Qar.
Import Qcw.
Import Qyq.
Import QqP Qazn QaAu QaqE QaBh QaHg Qaxu QrL Q9N QOL Qah8 Q0V Qavq QayU QafS QaYo Qanu.
Import QHS QF2 Qov Qii Qh1 Quk.
Import Qxg.
Import Qgk.
Import Quu.
Import Qwv.
Import Qq9.
Import QY QZ Qam.
Import HostMemory.
Import QJn QJe.
Import QRj QIf.
Import QlV.
Import Qre.
Import QlN QHo Qv4 Qnt QvF.
Import QP2 QOV Qu7 Qyq Qse QHx QbE.
Import QPl.
Import QQ4 QQ5 Qtp QxV.
Import QF2.
Import QQE QnH.
Import QFK.
Import Qq9 Qn4 Qdh Qkf Qxg QpF Qub Qqz Qum QvV Qtd Qok.



Import QIW QOB QPU Qhz QnZ QdI.


Import QDn QPM QQo QPe.
Import QPw QRJ.
Import QOC.
Import QLt QLH QPu QM2 QOI.
Import Qaw QMw QBL QQC Qup Qbn QBq QrB QvG Qth Qa6 QkC Qy8 QQW QzX QpS QqS Qpm Qsg QdJ.
Import QKW QE0 QFL.
Import QOK.
Import QR4 Qim QQX QQY QPF QRq QQi QRX QQu QSe QSq QQv QS2 QTW.
Import QXz.


Import Quk.
Import QYR.

Import QIp.
Import Qgk.

Import Q0a.
Import QZ9 QKa.

Import QtZ.
Import QrA QBp QaQ.
Import Q0b QVe QTw Qik.
Import Q0n.
Import QTb QaaE Qaco QQh QFT Q2j QD7 Qh1.
Import Qamb Q9o Qanq QalF Qam1 Q9d QL0.
Import QQ7 QHq QajQ Q53 Qep QWM.
Import QbB QbZ Qh2 QyC Qh8 QVR QPC QdL QVI QwB QvQ QGi QqA QUX QVS QNl QVT QIz QfI QR5 QVZ Qdj QuJ QeS Qb8 Qrj Qnm QMS QbI Qhn Qdu QD1 QoA Qj3 QTj Qlq QPB QTr Qhy Qb7 Qe4 Qfk QSu QTI QTs Qrx QFI QVJ Qql Qag QOr QHa QVk QR6 QiB Qxw QPR QRc Qfs QeF QfY QfM QaL Qdz Qcd Qd8 Qem Qch QcN Qbi Qda QcK Qck ProtectedGlobal Qe7 Qbm QbJ QeD Qaj QbH QeA Qfb QcI QdY Qbq Qa0 Qa5 Qan QbR QcG QdH Qdn QcH Qcs QdO Qb9 QdB Qat QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qay Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy Qf9 Qfw QgJ Qb0 QgA Qgm QgG QfV QgI QgL QgB QeI Qgx QeG Qev Qd3 QdE QcU QeE QgC Qiq Qe6 QcC Qc2 Qic Qi1 Qa9 Qfy QiJ QkV QV3 QWD QW6 QX2 QA7 QKp QJ7 Qlg QHl Qzz Qtj QpB Qil Qby Qfq QXU QaB Qce QaM QbP QaC QfS QeY QcD QaI Qbs Qjd Qf3 Qga QfH QjF Qj7 Qj8 QhE Qe9 Qcg QcF QcV QjG Qg9 Qie Qft QhO Qg5 QeQ Qj9 Qg4 QdT QjO Qkg Qeb Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP Qg7 Qln QmP QkQ Qj4 Qva Qjb Qt3 Qo9 Qri QYa Qhw.
Import Qba.
Import Qaz.

Import Qbv.
Import Qa1.
Import QaV.
Import Qak.
Import Qav.
Import QaA.


Import Qcb.
Import QfB.


Import Qcc.


Import QFD.
Import QfE.
Import QBZ.



Import QLE.
Import QUh.
Import QcM.
Import QVo.
Import QVc.
Import Qn2.
Import QPc.
Import QWc.
Import QR2 Qd0.
Import QH5 QWd.
Import Qpz QVK.
Import QUI.
Import QMB.

Import QWy.

Import QVd QRE QRt QVy QG9.
Import QWW QWx Qhc Qfe QXg.
Import QSJ Qd1 QtE QpU Qb3 Qao Qcj Qab QaO QaY QdX Qdr Qcw Qng Qac QLz Qbx QcA Qbc QcR QdN Qc4.
Import Qka QfO QaG.
Import QrQ QT Qah QU Qap QlE QQ Qaf QcB QJ QN Qdi QiX Qau.
Import Qyg Qar Qam Qcr QaS Qa3 Qa2 QaD Qfx QaE Qb4 QY QZ QbG Qas QG Qaa.
Import Qc9 Qdo QhU Qad Qai QaJ QoP Qbw.
Import QcJ QGq Qax Qbb Qbj QbU Qbd QhX Qae QkW Qs1 Qsb QaP Qcv Qw7 QrY QXh QXq QjK Qbr.
Import QWu.
Import QdK QKl.
Import QT7 QWE Qd4 Qh6 Qbh.
Import QcO QS3 Qii Qj1 Qmf Qde Qd9 QgF Qgo QXe Qfl QLd QL1 QW7.
Import QUR QZE.
Import QqT QZP QhT QrE Qcx Qk1 QiI Qds QaX Qhh.

Import QJH QMz Qaor Qaih Qms Qe3 QaFo Qaoq Qdq Qbe QbX QmF QmB QTa QjV.

Import Qaec Qavn Qath Qavm.

Import Qayp.
Import QaNM QaF6 QaIi QaEB Qasl QNi QJU QBB QQ6.
Import QaOB QWt Qajz.
Import QanJ QalS QMk QM1 QqE QaeO Qui Ql2 QaH QF1.
Import QSP.
Import QU8.
Import QaBh QaU4 QaUb QaWU QaPq QZl QYW Qay8 Qew QLe QoF Qgn.
Import Qaeu.
Import Qaxu QaqE QaAu Qazn QqP Q55 QSr QCN QpC Qov QK1 QT6 Qpi Q2i QHP QUA QbN.
Import QHG.
Import QTn.
Import Qa4J.
Import QPt.
Import Qr9.
Import Qad8 QTU.
Import QoX Q4k QhY QbL QbV.
Import QlR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Qcx QmB Qa3 Qb8 QY QT Qah QU QmF Qax Qap QZ Qc2 Q0l QKq Qa1 Qdh QQ Qa2 Qai Qaf QJ QaY Qac Qew QkL Qaa Qbh QaQ Qam Qu6 Qar QG QkW QaNv Q7k QbB Qad QaX Qbe QbV Qdo.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import Qw7 Qa0V QTP Qbj Qab Qde Qby.
Local Opaque evaluate guestAst.
Import Qw7 Qew Qd0 Qtw QQ Qae QqP QYe QamC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhT Qde Qdq QjS QpC Qhh Qb4 QI9 QEw QkJ QJ Qad QZ Qav QaO Qai Qac QdB QaI Qap QQ QG QN QT Qaf Qab Qdv Qae Qay QcO Qah Qbv Qdr QaP QoP Qi1 QG1.
Import Qaz.
Import Qil.
Import QbR.
Import Qcv.
Import QgR.
Import Qf2.
Import Qpi.
Import Qrp.
Import Qcf.
Import Qcs.
Import Qfe.
Import Qco.
Import Qs9.
Import QfE.
Import Qd0.
Import QgZ.
Import Qb0.
Import QeI.
Import QXx.
Import QIK.
Import QIJ.
Import Qoo.
Open Scope N_scope.
Import Qam Qaj QY QbX QJH QMz.
Import QS7 Qcp QES QhZ QsV QiT Qt5.
Import QUc QoP Qi1 Qms.
Import QUb Qbj QaX Qar QiI Qk1 Qbd QE6 QaJ Qa2 Qa3 Qds Qby.
Import QUp Qbe QbV QbL Qdq.
Import Qtx QAx.
Import QBr QVq QfO Qka Qfq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI.
Import QB9 Qbm QbY QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QRo QOS QJG Qo4 Qfq QJO Qof QNL.
Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ QbQ.
Import QJk QcM Qci Qax.
Import Qbq.
Import QSo QUk QBr QFb QaG.
Import QQ1 QQT QPf QUM QlG.
Import QHD QQH QS1 QyQ QSn QiT Qbu ProtectedGlobal QaW Qbi QT3 QUB Qbg QbX.
Import QQK QHN.
Import HostMemory.
Import QSx Qah.
Import QUN.
Import QTV QVN Qam Qar Qew Qdo Qtx QBo QVp QkV Qng QmF QyQ QTT QiJ.
Import Qaw QRy Qc1 QPr Qas Qzy QyY QaE QRa QhL QGh QVC QWs QP3 QsS Qhq Qhr QS9 QaH QMq Qs0 QaS Qb2 Qag QXs QWO QGw QEh QbP QaA Qh4 QcP QpR QXD QGT Qey Qbx Qbk QsN QTO QLr QRz QuW Qdh Qcy QHY Qg2 Qpa QaQ Qmk QEx QGS QXE QXi QjU QJK QXF QWi Qa5 QXt QXG ReceiptHistoryRelocationStep QVf ReceiptHistoryCoveredDestroy Qa6 QN2 QE8 QOH QkH Qbh Qxu QNU Qbb QrJ QlA Qd5 Qbn QaT Qer QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP QjX QdJ Qdp Qjw Qim QbI QcT Qit Qwm QUP Qhg QRV Qwx Qfy QL9 QcS QR9 QWN Qq7 QWZ QWA QR3 QT5 QW4 QW0 QW8 QOi QYf Qvo Qsa Qvz QTy QK0 Qsb.
Import alignment.
Import panLang.
Import QH8.

Open Scope N_scope.
Import QXY QX3 QXW QXB QVg QwV QXp Qv9 QK4 QSL QXX QTv QXo QM6 QvS QXC QUq QeR Qbt QbC Qa4 Qbl Qbo QHd QV2 QzK.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QYB QYX QJT QV9 QvC QnM QyS Qda Qbr QxN Qzm QpY.
Import panLang.
Import QY4 QX1.
Import panLang.
Import Qs1 Qdx QXA Qcx QNc QMM QHW QJ1 QXV QxB QIt QbS QO7 QIa Qrq QI2 QMF QQS QMT Qyk QoC Qhu QuX QEF QGr Qli QWB QMW Qhx QLR Qk0 QM8 QJ8 QKZ QEG QRI QFc QzL QoJ QDv QuS QX4 QTf QDU QXH QTg QOn QNI QU1 QZ2 QbU.
Import QD8 Qru QFy QJm QYq Qev QeG Qcb Qkm Qbd Qc4 QST QrY QqT QiX Qdi QcB QrQ QlE QqV Quh QJF QFj.
Import alist.
Import QdC Qau QcA QcR QdN QkW QlX QIM QNg QHt Qni.
Import panLang.
Open Scope N_scope.
Import QzE Qrp Qvz Qsa Qvo QahM QatW Qew Qcx Qgk QHP Qcb QKN QmF.
Open Scope N_scope.
Import Qru QeI Qd3 QdE.
Local Opaque evaluate guest_table guestAst.
Import QapD.
Import QkL.
Import QvP QbL Qar QbV Qdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q2g Qik QkF Qcx QkM QhU Q3O Qvb Q3D Qb7 QY QT Qah QU QZM Qap QaT Qak QQ QcP Qtl Qp3 QNF Qab Qai QjS Qaf QJ Qc9 Qpa Qaa QFH QaH QaQ QFw QN Qam QG Qad QsN.
Import QcJ Qcc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QYd QT1 Qew Qa5 Qcb Qbb Qbr QaV QbY QjU QiT QkX QZU Qhc QhX QjK QdW Qau QaL.
Import Q5P Q5F Qdo QmB QhY QhL Qha QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qgo Qg0 Qae Qpa Qhq Q3P Qag Qik QE7 Qac.
Import QVV.
Import Qbj.
Import Qax Qbq Qbc QHD.
Import Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Import Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabE QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Qaos QarY Q1Q.
Import QaZ QJk.
Import QbT QaY Qak8 QaL QlG.

Import Q1Q QadR Qars Qaw0 QnR QaD QFb Qfq QcK Qac.
Import QaLI QaMf QaMV.
Import Qav QaNN.
Import QfO.
Import QkL QkF Qsa Qvo Qvz Qrp QOi Qdw Qaw QkC QbE Qa2 QN.
Import Qim QbU Qau0 Qbd.
Import Qd0.
Import Qbn Qn4.
Import Qdh QYL.
Import QHH Qqz QapQ QHd QWP Qart QIR Qaim QaaV QafR Qaga Qsg Qpm.
Import Qarf QgZ Qr2 QaQ QjV Qad.
Import Qbh QiB QYw QaH Qar Qacg Qby.
Import QdI QnZ QfI Qhg.
Import Qui Qhz QlV Qnt.
Import QEx.
Import QOo Qae3.
Import Qakj.
Import Q2H.
Import Qazo Qgo QaS QaJ QqS QbT Qap.
Import QagN Qakk QiT.
Import Qbs Qa5.
Import QVD.
Import QanX QJ6 QbX Qhh QaO.
Import QanI Q29 QD7.
Import QalT.
Import QacY QUA.
Import Qj1.
Import QamP Qmf Qlg Qbg Qao Qab.
Import QF9 QL0.
Import QrA QBp QZ Qfe QKD.
Import Q55 QhY Qag.
Import QQ QQL QQw QOv QaY QnM Qh4.
Import Qr9 QabD QamQ QOW QqP Qgk Qov.
Import QQ7 QakF.
Import QHS QF2 Qii Qh1 Quk.
Import Qxg.
Import Quu.
Import Qwv.
Import Qq9.
Import QY Qam.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qaw Qcx Ql2 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import QJE QFA QF4 QaV Qax QBm Qa0 QabL.
Import extra.
Import QRj.
Import Qre.
Import QlR Qri Qil Qde QlN QHo Qv4 QvF.
Import QP2 QOV Qu7 QHx QbE.
Import QKW QPl.
Import QQ4 QQ5 QaX QbV.
Import QF1.
Import QOK QQE.
Import Qik QPu.
Import QwB.
Import Qcw QbL QiB.
Import QIW Qpi QOB QPU Qdq QnZ QdI Qds Qdo.
Import QjV.
Import Qzz Qbj QrE Qd9 QfI QiJ QBB.
Import QDn QPM QQo QPe.
Import QPw QNi QRJ QOC.
Import QLt Qim.
Import QLH QM2 QOI.
Import QMw QBL QQC QQW.
Import QFL Qa3 Qbe QaJ QaH.
Import QQX QQY QPF QRq QQi QRX QQu QSe QSq QQv QS2.
Import QR4 Qbh QTW.
Import QZb QcJ.
Import QTF QRk QsH QlO QhY QpF.
Import QHR QaiR Ql9 Qah Qbc QbJ Qaf Qaa QaQ.
Import QM4 QK1 QYL Q2v Qhq Qh1 QF9 Qov QqP QWt.
Import Qha Qgn QhL.
Import Qaew Qac.
Import QIR.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import QM4 QHH Qae3.
Import Qakj QTF QF9 Qad.
Import QaDq.
Import Q2H.
Import QyS Qap QbT.
Import QagN Qakk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QrQ Qcx QmB QY QT Qah QU QbX Qap QrY QlE QpC QQ Qai Qaf QcB QJ Qs1 Qew QN Qar QG Qdi QiX Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QqT QLq Qkc Qn0.
Import Qka Qa2 QaD Qar QaX Qam QY QaG QXn Qo0 QeC QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9 QhZ.
Import QTu QJ9.
Import Qzp.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QkD QY QtU QaL QQ QcP Qbi Qab Q7a QJ QtY QsS Qey Qa5 QN QG QoR Qkc Qao QvP Q7I.
Open Scope N_scope.
Import QlO QsH Qby Qaz.
Import Q2G QF9 QRk QOv Qmf QoX Qj1 Qlg QpF QnH Qcx QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qc9.
Import Qgn Qh4 Qav Qak Qr9 QrA QlR Qn0 QcN.
Import QM4 Q7A QQL QOW Qdo QbG.
Import Qni Quh Qoo Qkm QCB QbH Q8H Qbr QaV Qcb Qbb QkX Qbv Qah Qb0.
Import Qik Qfe.
Import Qam4 QOd QXr Qamp QBo QBm Qzm Qxn QafF QfZ Qda QZ QnM QvS QQw.
Import QOo Qam5 QanK QamD QMG Qru Qc4 QQV.
Import QaiB.
Import Qahr.
Import Qrp.
Import QHH.
Import QYY Qdx QaO.
Import Qaa.
Import QabG Qm7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb0 QbX QnM Qhu Qao Qa5 Qbi QJ Qac QiT QbB Qew Qn0 Qzp QEG QvC QOc QFc QzE Qacp QD8 QWP Qsa QaaG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QrL Qru Qav Qak Qab Qaeo Qala Q0e QOd QMG QTF QlO QsH Qfe QXr QvS QBo.
Import Qap6 QOo QVD Qqz.
Import QacG QadS Qaga QaaV QafR Qanr Q2k Q9y Q9O QatX QatY Qag3 QHd QzE Qrp Qsa Qvo Qvz Qaim Qok QcB QcC QIR Qka QfO QsS QHR QHH QmF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhT Qde Qdq QjS QpC Qhh Qb4 QI9 QEw QkJ QJ Qad QZ Qav QaO Qai Qac QdB QaI Qap QQ QG QN QT Qaf Qab Qdv Qae Qay QcO Qah Qbv Qdr QaP QoP Qi1 QG1.
Import Qaz.
Import Qil.
Import QbR.
Import Qcv.
Import QgR.
Import Qf2.
Import Qpi.
Import Qrp.
Import Qcf.
Import Qcs.
Import Qfe.
Import Qco.
Import Qs9.
Import QfE.
Import Qd0.
Import QgZ.
Import Qb0.
Import QeI.
Import QXx.
Import QIK.
Import QIJ.
Import Qoo.
Import QbB.
Import Qh1.
Open Scope N_scope.
Import Qam Qaj QY QbX QJH QMz.
Import QS7 Qcp QES QhZ QsV QiT Qt5.
Import QUc QoP Qi1 Qms.
Import QUb Qbj QaX Qar QiI Qk1 Qbd QE6 QaJ Qa2 Qa3 Qds Qby.
Import QUp Qbe QbV QbL Qdq.
Import Qtx QAx.
Import QBr QVq QfO Qka Qfq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI.
Import QB9 Qbm QbY QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QRo QOS QJG Qo4 Qfq QJO Qof QNL.
Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ QbQ.
Import QJk QcM Qci Qax.
Import Qbq.
Import QSo QUk QBr QFb QaG.
Import QQ1 QQT QPf QUM QlG.
Import QHD QQH QS1 QyQ QSn QiT Qbu ProtectedGlobal QaW Qbi QT3 QUB Qbg QbX.
Import QQK QHN.
Import HostMemory.
Import QSx Qah.
Import QUN.
Import QTV QVN Qam Qar Qew Qdo Qtx QBo QVp QkV Qng QmF QyQ QTT QiJ.
Import Qaw QRy Qc1 QPr Qas Qzy QyY QaE QRa QhL QGh QVC QWs QP3 QsS Qhq Qhr QS9 QaH QMq Qs0 QaS Qb2 Qag QXs QWO QGw QEh QbP QaA Qh4 QcP QpR QXD QGT Qey Qbx Qbk QsN QTO QLr QRz QuW Qdh Qcy QHY Qg2 Qpa QaQ Qmk QEx QGS QXE QXi QjU QJK QXF QWi Qa5 QXt QXG ReceiptHistoryRelocationStep QVf ReceiptHistoryCoveredDestroy Qa6 QN2 QE8 QOH QkH Qbh Qxu QNU Qbb QrJ QlA Qd5 Qbn QaT Qer QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP QjX QdJ Qdp Qjw Qim QbI QcT Qit Qwm QUP Qhg QRV Qwx Qfy QL9 QcS QR9 QWN Qq7 QWZ QWA QR3 QT5 QW4 QW0 QW8 QOi QYf Qvo Qsa Qvz QTy QK0 Qsb.
Import alignment.
Import panLang.
Import QH8.

Open Scope N_scope.
Import QXY QX3 QXW QXB QVg QwV QXp Qv9 QK4 QSL QXX QTv QXo QM6 QvS QXC QUq QeR Qbt QbC Qa4 Qbl Qbo QHd QV2 QzK.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QYB QYX QJT QV9 QvC QnM QyS Qda Qbr QxN Qzm QpY.
Import panLang.
Import QY4 QX1.
Import panLang.
Import Qs1 Qdx QXA Qcx QNc QMM QHW QJ1 QXV QxB QIt QbS QO7 QIa Qrq QI2 QMF QQS QMT Qyk QoC Qhu QuX QEF QGr Qli QWB QMW Qhx QLR Qk0 QM8 QJ8 QKZ QEG QRI QFc QzL QoJ QDv QuS QX4 QTf QDU QXH QTg QOn QNI QU1 QZ2 QbU.
Import QD8 Qru QFy QJm QYq Qev QeG Qcb Qkm Qbd Qc4 QST QrY QqT QiX Qdi QcB QrQ QlE QqV Quh QJF QFj.
Import alist.
Import QdC Qau QcA QcR QdN QkW QlX QIM QNg QHt Qni.
Import panLang.
Open Scope N_scope.
Import QzE Qrp Qvz Qsa Qvo QahM QatW Qew Qcx Qgk QHP Qcb QKN QmF.
Open Scope N_scope.
Import Qru QeI Qd3 QdE.
Import QajU QaF7 QUu QlO QrL QOL Q0V Qcf QKq Qdx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QayG QzE Qrp QST QajU.
Import QahL QSz QlO QMG QPv QIM QaHz QcR Qkm QQV Qni QJm Qd0 Qdx QHt Qaca Qab9 Qru QsH QrL Qc4 QdN QaV QbX Qab QQ.
Import QbB QbZ Qh2 QyC Qh8 QVR QPC QdL QVI QwB QvQ QGi QqA QUX QVS QNl QVT QIz QfI QR5 QVZ Qdj QuJ QeS Qb8 Qrj Qnm QMS QbI Qhn Qdu QD1 QoA Qj3 QTj Qlq QPB QTr Qhy Qb7 Qe4 Qfk QSu QTI QTs Qrx QFI QVJ Qql Qag QOr QHa QVk QR6 QiB Qxw QPR QRc Qfs QeF QfY QfM QaL Qdz Qcd Qd8 Qem Qch QcN Qbi Qda QcK Qck ProtectedGlobal Qe7 Qbm QbJ QeD Qaj QbH QeA Qfb QcI QdY Qbq Qa0 Qa5 Qan QbR QcG QdH Qdn QcH Qcs QdO Qb9 QdB Qat QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qay Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy Qf9 Qfw QgJ Qb0 QgA Qgm QgG QfV QgI QgL QgB QeI Qgx QeG Qev Qd3 QdE Qe3 QcU QeE QgC Qiq Qe6 QcC Qc2 Qic Qi1 Qa9 Qfy QiJ QkV QJU QV3 QWD QW6 QX2 QA7 Ql2 QKp QJ7 QlR Qlg QHl Qzz Qtj QpB Qil Qby Qfq QXU QaB Qce QaM QbP QaC QfS QeY QcD QaI Qbs Qjd Qf3 Qga QfH QjF Qj7 Qj8 QhE Qe9 Qcg QcF QcV QjG Qg9 Qie Qft QhO Qg5 QeQ Qj9 Qg4 QdT QjO Qkg Qeb Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP Qg7 Qln QmP QkQ Qj4 Qva Qjb Qt3 Qo9 Qri QYa Qhw QLe.
Import Qba.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qbv.
Import Qbb Qbr QG Qau QQ Qa1.
Import Qaa QaV QcA.
Import SourceSemantics.
Import Qab Qak.
Import lemmas.
Import Qav QY Qap.
Import QaA.
Import Qdr.
Import Qb4.
Import Qcb.
Import alignment.
Import QfB.
Import extra.
Import option.
Import QbX Qas.
Import QoF.
Import asm.
Import list.
Import alist.
Import Qcc Qhc.
Import ffi.


Import QFD.
Import QfE.
Import QBZ.

Import QgF.

Import QLE.
Import QUh.
Import QcM.
Import QVo.
Import QVc.
Import Qn2.
Import QPc.
Import QWc.
Import QR2 Qd0.
Import QH5 QWd.
Import Qpz QVK.
Import QUI.
Import QMB.

Import QWy.

Import QKl QVd QRE QRt QVy QG9.
Import QWW QWx Qhc Qfe QXg.
Import QSJ Qd1 QtE QpU Qb3 Qao Qcj Qab QaO QaY QdX Qdr Qds Qcw Qng Qac QLz Qbx QcA Qbc QcR QdN Qc4.
Import Qka QfO Qbe Qk1 Qhh QaG.
Import QrQ QT Qah QU QbX Qap QlE QQ Qaf QcB QJ QN Qdi QiX Qau.
Import Qfl Qyg Qar Qam Qcr QbV QbN QaS Qa3 Qa2 QaD Qfx QaE Qb4 QY QZ QbG Qas QG Qaa.
Import Qc9 Qdo QhU QTa Qew QmF QaX Qad Qai QaJ QoP Qbw.
Import QcJ QGq Qax Qbb Qbj Qcx QmB QbU Qbd QhX Qae QkW QqT Qs1 Qsb QaP Qcv Qw7 QpC QrY QXh QXq QjK Qbr.
Import HostMemory.
Import QLd QWu QL1.

Import QdK QoF QKl.
Import QT7 QWE Qd4 Qh6 Qbh.
Import QcO QS3 QqE QbV Qii QjV Qj1 Qmf Qde Qd9 QgF Qdq QbL Qgo QXe Qfl QLd QL1 QW7 QQ6.
Import Qgn QJU QLe QBB QUR QYW QZl QZE.
Import QCN QqT QZP Qpi QhT QrE Qew Qcx Qk1 QiI Qds QaX QpC Qhh.
Import QSr Qaxb Qauw QaE Qb4.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QsV QhZ Qaqn Qaxa QG3.

Import QOL QcJ.
Import QbX QI9 QkJ QiX QcB QEN QtE QrQ QIj QpU QqV.
Import QrL QYe Qah8.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw Qby QhT Qde Qdq QjS QpC Qhh Qb4 QI9 QEw QkJ QJ Qad QZ Qav QaO Qai Qac QdB QaI Qap QQ QG QN QT Qaf Qab Qdv Qae Qay QcO Qah Qbv Qdr QaP QoP Qi1 QG1.
Import Qaz.
Import Qil.
Import QbR.
Import Qcv.
Import QgR.
Import Qf2.
Import Qpi.
Import Qrp.
Import Qcf.
Import Qcs.
Import Qfe.
Import Qco.
Import Qs9.
Import QfE.
Import Qd0.
Import QgZ.
Import Qb0.
Import QeI.
Import QXx.
Import QIK.
Import QIJ.
Import Qoo.
Open Scope N_scope.
Import Qam Qaj QY QbX QJH QMz.
Import QS7 Qcp QES QhZ QsV QiT Qt5.
Import QUc QoP Qi1 Qms.
Import QUb Qbj QaX Qar QiI Qk1 Qbd QE6 QaJ Qa2 Qa3 Qds Qby.
Import QUp Qbe QbV QbL Qdq.
Import Qtx QAx.
Import QBr QVq QfO Qka Qfq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qak QMJ QJN Qcj QLF QE5 QIG Qdy QdS QkD QJ Qan Qa7 QU QG QQ QN QT Qaa Qav Qai QeP Qdg Qae Qad QeU Qat QMI.
Import QB9 Qbm QbY QbG Qob QaI QaC Qaj QY Qap QbJ Qbc QfZ Qah QZ.
Import QK5 Qb3 Qao Qws.
Import QML QNk QiO Qab QMY QbT Qkc.
Import QdL QJ5 Qqw Qch QtY QLp QNw Qcd Qck QaP QKH QJz QeX.
Import QJY QgX QM7 QMZ QaL Qac.
Import QgO QNV QOs QNW Ql4 QoR QMR QK9 QMK Qd6.
Import QtU QBl QsL Qxb QcD Qba.
Import QRo QOS QJG Qo4 Qfq QJO Qof QNL.
Import QQq QLL Qtf.
Import QQU QRf QIv QaD QeN.
Import QRT QaB Qmd Qsh.
Import QaZ QbQ.
Import QJk QcM Qci Qax.
Import Qbq.
Import QSo QUk QBr QFb QaG.
Import QQ1 QQT QPf QUM QlG.
Import QHD QQH QS1 QyQ QSn QiT Qbu ProtectedGlobal QaW Qbi QT3 QUB Qbg QbX.
Import QQK QHN.
Import HostMemory.
Import QSx Qah.
Import QUN.
Import QTV QVN Qam Qar Qew Qdo Qtx QBo QVp QkV Qng QmF QyQ QTT QiJ.
Import Qaw QRy Qc1 QPr Qas Qzy QyY QaE QRa QhL QGh QVC QWs QP3 QsS Qhq Qhr QS9 QaH QMq Qs0 QaS Qb2 Qag QXs QWO QGw QEh QbP QaA Qh4 QcP QpR QXD QGT Qey Qbx Qbk QsN QTO QLr QRz QuW Qdh Qcy QHY Qg2 Qpa QaQ Qmk QEx QGS QXE QXi QjU QJK QXF QWi Qa5 QXt QXG ReceiptHistoryRelocationStep QVf ReceiptHistoryCoveredDestroy Qa6 QN2 QE8 QOH QkH Qbh Qxu QNU Qbb QrJ QlA Qd5 Qbn QaT Qer QaY QWf QP7 QQR QVB Qqt QWr Qdw QgP QjX QdJ Qdp Qjw Qim QbI QcT Qit Qwm QUP Qhg QRV Qwx Qfy QL9 QcS QR9 QWN Qq7 QWZ QWA QR3 QT5 QW4 QW0 QW8 QOi QYf Qvo Qsa Qvz QTy QK0 Qsb.
Import alignment.
Import panLang.
Import QH8.

Open Scope N_scope.
Import QXY QX3 QXW QXB QVg QwV QXp Qv9 QK4 QSL QXX QTv QXo QM6 QvS QXC QUq QeR Qbt QbC Qa4 Qbl Qbo QHd QV2 QzK.
Import panLang.

Open Scope N_scope.
Import alignment.
Import QYB QYX QJT QV9 QvC QnM QyS Qda Qbr QxN Qzm QpY.
Import panLang.
Import QY4 QX1.
Import panLang.
Import Qs1 Qdx QXA Qcx QNc QMM QHW QJ1 QXV QxB QIt QbS QO7 QIa Qrq QI2 QMF QQS QMT Qyk QoC Qhu QuX QEF QGr Qli QWB QMW Qhx QLR Qk0 QM8 QJ8 QKZ QEG QRI QFc QzL QoJ QDv QuS QX4 QTf QDU QXH QTg QOn QNI QU1 QZ2 QbU.
Import QD8 Qru QFy QJm QYq Qev QeG Qcb Qkm Qbd Qc4 QST QrY QqT QiX Qdi QcB QrQ QlE QqV Quh QJF QFj.
Import alist.
Import QdC Qau QcA QcR QdN QkW QlX QIM QNg QHt Qni.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QadS Qart Qrp Qvz Qd0 Qfq.
Import Qm7.
Import QacG Q9O QaIk QzE QIR QlO QsH QSz QHH Qhu.

Import Qbam QaaV QaU5 Qaot QaIj Qae4 QayG Q2k Q9y Qag3 QajU Qsa Qvo QahM Q9N Qahs.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import QaVY Qa4R QaMY QbjH.
Import Qa6d.
Import QaOG.

Import Qa4M Qag3 Qvo QhT Qpi QNI QU1 QHP Qvz Qbb9 Qae4.
Import QafS QaAY QaEE Qas6 QaLK.
Import Qnl QbbM QaXv QkW Qm0 Qm1 Qhc Qah8.


Import QN QT QJ Qaf QaL Qdz Qah Qd8 Qem Qch QcN QbB Qbi Qda QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Qbb Qe7 QbJ QeD Qau QQ.
Import Qaa QbH QcA Qfb QcI QdY Qbq Qa5 Qae Qan QbR.
Import Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import Qav QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import Qfr Qa0 Q00.
Import Qfw QdX.
Import Qc4 QdN Qac.
Import QcR Q5T QoP QLz QcB QaO Qai QaY.
Import Qazu QaoG QaDH QlE.

Import Qao0 QpU Qay.
Import QaL8.

Import QaPd.

Import QaPe.
Import Qaj0.
Import QaH4 QaMH QaIy Qgm Qacf Qad Qba Qdr.
Import QaOn QaOm.

Import Qaoj.
Import Qcu QaB QXL QaFW.
Import Qms QG3 QaJA QaKM QaG8.
Import Qaoq.
Import QaLn Qap QY.
Import QgY QhN Qcd QqV QaPf Qb4.

Import Qkm QcM Qey Qatb QaA QJH Qaak Qlf QaE QKq QsV QaDf Qaor Qaih QlO Qahs Q0V QamS QOL QaDo Qhu QCB Qa2p QaZK QUu.
Import QeA QfZ Qbr QaV.
Import Qa1a Qa2q QboU.
Import Qaxu QCN QpC.
Import Qb0 Qnv QhX Qxn QaVS.

Import Qcw Qit QhY QbG Qd0 QvE QaH6 QaFB QaH5 QaVp Qa3h QbX QaPi QaiR QI5 QcJ Qa1 Qcc Qa7t QUR Qs1 Qew Qa3n Qlg Qj1 QaYa QiX QbV Qdp QSr.
Import QrL QqP QYe QbgX QaNG Qgk Qov QaNH.
Import Qa0P.
Import Qa4G.
Import Qbjw.

Import QaIn QaHg QaqE QaW7 QbuR Qbo3 QbCa Qbyn QbFQ QbPe.
Local Opaque evaluate guest_table guestAst.

Import QaK7 Qat Qaa8.
Import QaOG QaMY Qa7 QaBU Qb3 QpU.

Import Qbkt QJN Qau3 QaMv QCF Qbr QaV Qoq QzC Qyw QgO Qbaw Qdg QaP.

Import QbFR QbhO QMe Qba8 Qid Qb5 QJE Qax Qch Qdz Qck QcK Qcd.


Import Qa36.
Import QafB.












Import Qaf.
Import QdF QbJ QbH.
Import QqB QSm.
Import QiS Qabc.
Import QbA QaK QcX Qqb Qaq Qb1 Qcm Qa0 QWe QAH.
Import QblA.
Import QeB.




Import QSX.
Import QRC QuP.
Import Qba2 Qbih Qan QU Qac.
Import QaWj QaDJ Qbgh Qvh Qbii.
Import Qa6O.


Import Qa2L.
Import Qbng Qbgi.


Import Qbkz Qmh Qx0.
Import QhK QmZ QNJ Q93.

Import QavI.
Import QaRr Qav QeP Qdv Qay QbF QaN3 Qmw QmW QaTr Qzi QzG QaTq.

Import QY5 QaVr QoS Qvd QxL Qai QaR QbS.
Import QuI Qdl Qec QbD.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.

Import QBJ QnS Qu2.
Import Qafc Qn7 QaTy.
Import QbcP Qa7U QaUC.
Import QaMv.
Import Qj5 Qbsp Qa0d Qbij.
Import QAA Qq6 Qrg Qagv Qt4 QC1 Qvt QatH QaO QBb Qaa Qa7 QbWj QbWg QbWh QbdX.
Import QaqF QaUc Qaob QbT Qa6r QbFS Qb75 Qb76 Qb77.
Import QaN QaF.

Local Opaque evaluate guest_table guestAst source_work.
 
Import QdNI.
Definition bloom_price:N:=41000000000000000000000.
Lemma bloom_lookup:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(block_bloom_mark(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma no_bloom_body f ps p sh:FLOOKUP guest_table f=Some(ps,(p,sh)) ->block_bloom_mark p=false.
Proof.
intro D;unfold guest_table in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque guest_table.
 
Definition at_call (s:S)(p:prog 64)(u:S):=(p=block_bloom_call /\u=s) \/
exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt /\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom") then Some bloom_price else None.
Definition bloom_call_price:N:=statement_steps block_bloom_call+bloom_price.
Lemma call_quote:QdD.normal_quote_using(fun _ _=>None)bloom_only block_bloom_call=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work (s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qfz.work_at(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qfz.work_at s block_bloom_call bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.contextual_quote(at_call s)block_bloom_mark _ (fun _ _=>None)bloom_only _ block_bloom_call bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _ [(-> & ->)|(ls & rt & En & ->)]Step.
+ right;unfold block_bloom_call,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+ exfalso;destruct En as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as <-|discriminate Q].
destruct V as[(-> & ->)|(ls & rt & En & ->)].
+ exfalso.
pose proof(no_bloom_body f ps block_bloom_call sh D)as X;clear -X;vm_compute in X;discriminate X.
+ exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value (s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as <-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(block_bloom_mark p))(Qc8.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order (t:S) raw safe:block_log_layout t raw safe ->block_bloom_layout t raw safe.
Proof.
intros(A & B & C & R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry (start e s:S) he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start bloom_allocation e ->reached QG.entry_call start block_bloom_call s ->
heap_ptr_at e he ->w2n he<=w2n heap_limit ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->block_log_rows e bo raw data m cap ->
lreach bloom_allocation e block_bloom_call s ->Qfz.work_at s block_bloom_call bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(reached_bloom_layout start s block_bloom_call M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QdS.lreach_deccall _ _ _ _ _ _ _ _ R)as[(Bad & _)|(pc & ls & sh & val & z & (vs & Args & Look & _) & Call & _ & Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Me),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 256) val(proj1 Me)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at e p)in Hp;unfold heap_ptr_at in He,Hp;rewrite He in Hp;injection Hp as <-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in * end.
assert(Sb:s=b).
{ destruct(QdS.lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(w & _ & Right)]];[discriminate Bad| |].
- destruct(QdS.lreach_first _ _ _ _ Left)as[(_ & E)|(q & u & E & _)];[exact E|inversion E].
- exfalso;pose proof(Qc8.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in *;clear Sb s.
assert(Lb:has_word b(strlit "bloom")he)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e |+(strlit "heap_ptr",ValWord(heap_next he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h & _ & X & _);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs & Vals & Look & _).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as <-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qfz.work_at ?x _ _=>set(entry:=x)end.
assert(O:has_word entry(strlit "out")he)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:has_word entry(strlit "logs")raw)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:heap_ptr_at entry(heap_next he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(heap_next he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:bloom_setup entry(heap_next he(n2w 256))he sponge_state_address sponge_pad_address sponge_frontier).
{ unfold bloom_setup;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(block_log_rows_layout e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans (eq_refl:memory entry a=memory b a) (f_equal (fun mem=>mem a) Mb))) as(Count & _ & Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L (layout_order _ _ _ Cells) _).
rewrite Count.
destruct Rows as(h & _ & _ & Front & (_ & _ & Fits & Low & High & Top) & _).
change(w2n heap_limit)with 2952790016 in Top.
change(w2n sponge_frontier)with 2701132496 in Front;lia.
Qed.

Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>ends_late d s0 k ->loop_exit_facts(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->covered_budget block_bloom_call bloom_call_price.
Proof.
intros Two Exits;refine(covered_budget_late d _ _ _).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ literal_indexed(covered_both _ _ covered_histories Exits)))).
intros input ctxt s0 k (D & (Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout) & (Meter & _) & Exit) Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0) in *.
assert(Roots:timed_driver_meter start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(seeded_executing_records input ctxt s0 k D Roots Next)as Records.
destruct(above_heads_supply_inputs input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:execution_index_entries start).
{ apply(execution_entries_from_prefix input ctxt s0 k D Sites (Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(all_indexed_descriptor_inputs input ctxt s0 k D Sites Entries)as Inputs.
destruct(checked_pair_order start M B(live_saved_pairs_sound _(proj1 M)Sites))as(U & P).
destruct(raised_transaction_cut QG.entry_call start 0 U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _);destruct(Inside(N.le_0_l _))as((Seeds & _) & _).
destruct(bloom_call_path start s M As)as(b & last & e & Rb & Tail & Way & Rest).
assert(Ce:1+1<=clock e).
{ pose proof(late_exit d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Rest))as Z;lia. }
destruct(rows_at_bloom input ctxt s0 k 1 b last e D U1 P1 Seeds(withdrawal_vectors input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>list_checked_vectors start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late) Rb Tail Way Ce)as(bo & raw & data & m & cap & he & Ae & He & Le & Bo & Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End QbKM.

Module QdNJ.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI.
Definition chunks (x:N):=(heapEnd-x+63)/64.
Lemma chunks_drop x:x<heapEnd ->chunks(x+64)<chunks x.
Proof.
intros L;unfold chunks;pose proof(N.div_mod (heapEnd-x+63)64 ltac:(lia));pose proof(N.mod_lt (heapEnd-x+63)64 ltac:(lia)).
pose proof(N.div_mod (heapEnd-(x+64)+63)64 ltac:(lia));lia.
Qed.
Definition chunk_rank {F} (s:state 64 F) :=
match eval s hash_ptr with Some(Val(Word w))=>chunks(w2n w) | _=>0 end.
Local Opaque guest_table evaluate.
Lemma chunk_progress {F} (s t:state 64 F) : mapped s -> evaluate(sha_step,s)=(None,t) ->
chunk_rank t<chunk_rank s.
Proof.
intros M E;pose proof E as Run;unfold sha_step in E;destruct (seq_done _ _ _ _ E) as (u & C & S).
destruct (discard_done _ _ _ _ C) as [_ [vs args]];cbn [extra.OPT_MMAP] in args.
destruct (eval s (Var Global (strlit "sha_st"))),(eval s hash_ptr) as [actual|] eqn:ptr;try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (sha_call_reads s u _ hash_ptr _ M A C) as Valid.
pose proof (counter_effect_sound (strlit "p") sha_step 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") sha_step 64 eq_refl s idx I) as Inc.
rewrite Run,(proj1 WORD_ADD_0) in K;rewrite Run in Inc.
unfold chunk_rank,hash_ptr;rewrite A,(indexed_pointer _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn [ValWord];unfold writable_base in Valid;unfold word_add at 1;rewrite w2n_n2w;
change (w2n (n2w 64:word 64)) with 64;rewrite N.mod_small;
[apply chunks_drop;lia|change heapEnd with 33806089704 in *;change (dimword 64) with 18446744073709551616;lia].
Qed.
End QdNJ.

Module Qb1t.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QdNJ Q19 Qlj QaM0 QaZ Qy9.
 
Definition sha_loop_guard:exp 64:=match sha_body with Seq _ (Dec _ _ _ (Seq (While g _) _))=>g|_=>Const (n2w 0) end.
Lemma sha_shape:sha_body=Seq (match sha_body with Seq a _=>a|_=>panLang.Skip end) (Dec (strlit "i") One (Const (n2w 0)) (Seq (While sha_loop_guard sha_step) (match sha_body with Seq _ (Dec _ _ _ (Seq _ q))=>q|_=>panLang.Skip end))).
Proof. reflexivity. Qed.
Definition sha_loop_work:N:=4290000000000.
Lemma sha_step_limit F:@fine_budget F statement_steps sha_step 8100.
Proof.
intros s r t k M E G W;refine(N.le_trans _ _ _ (normal_quote_sound _ (sharp_sound F) sha_step 8078 _ s r t k M E G W) _);vm_compute;first[reflexivity|discriminate].
Qed.
Lemma sha_loop_fine F:@fine_budget F statement_steps (While sha_loop_guard sha_step) sha_loop_work.
Proof.
intros s r t k M E Ok W.
set(inv:=fun (st:state 64 F) n=>mapped st /\ n=1+chunk_rank st).
eapply N.le_trans.
- eapply(ranked_fine_work statement_steps sha_loop_guard sha_step inv 8100);[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st n v ret u [T ->] guard nz pos Run Good;split.
+ intros j;exact(sha_step_limit F (dec_clock st) ret u j T Run Good).
+ destruct ret as [ex|];[destruct ex|];try lia.
* exfalso;exact(no_continue sha_step eq_refl _ _ Run).
* exists (1+chunk_rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run T)|reflexivity]].
apply N.add_lt_mono_l;exact(chunk_progress (dec_clock st) u T Run).
- assert(Cap:chunk_rank s<=chunks 0) by(unfold chunk_rank;destruct(eval s hash_ptr)as[[[w]| | ]|];try lia;unfold chunks;apply N.Div0.div_le_mono;lia).
apply N.le_trans with(m:=statement_steps(While sha_loop_guard sha_step)+(statement_steps(While sha_loop_guard sha_step)+8100)*(1+chunks 0));[apply N.add_le_mono_l,N.mul_le_mono_l;lia|vm_compute;discriminate].
Qed.
Definition sha_env (f:mlstring):=if bool_decide(f=strlit "sha256_finish") then Some 417 else sharp_lookup f.
Lemma sha_env_sound F:@normal_env F sha_env.
Proof.
intros f args p sh n D;unfold sha_env;destruct(bool_decide _) eqn:B;[|exact(sharp_sound F f args p sh n D)].
apply bool_decide_spec in B;subst f;intros [= <-];exact(QaM0.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition sha_quote:=normal_quote_using (fun _ _=>Some sha_loop_work) sha_env sha_body.
Definition sha_price:N:=Eval vm_compute in match sha_quote with Some k=>k|None=>0 end.
Print sha_price.
Example sha_quote_checked:sha_quote=Some sha_price.
Proof. vm_compute;reflexivity. Qed.
Lemma some_value (a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem sha_work F:@fine_budget F statement_steps sha_body sha_price.
Proof.
refine(@normal_quote_using_sound F (fun _ _=>Some sha_loop_work) sha_env (sha_env_sound F) sha_body sha_price _ sha_quote_checked).
rewrite sha_shape;cbn [loop_obligations].
split;[vm_compute;repeat split|split;[|vm_compute;repeat split]].
intros extra H;apply some_value in H;subst extra;intros s r t k M E Nt W;pose proof(sha_loop_fine F s r t k M E Nt W);lia.
Qed.
Local Transparent guest_table guestAst.
Lemma sha_decl:FLOOKUP guest_table (strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(sha_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition requests_table:specs:=[(strlit "heap_mark",cost_only 2);(strlit "heap_release",cost_only 5);(strlit "alloc",cost_only 84);(strlit "sha256",cost_only sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ release_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ sha_decl (sha_work F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n (o:panSem.v 64) c m a0 (l:env) (_:world) (k:N):Prop:=exists i,inside a (16*i) /\
l=[(strlit "i",ValWord (n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p (16*i) ->ordinaryDomain (p+n2w i*n2w 16)%w ->ordinaryDomain (p+(n2w i*n2w 16+n2w 8))%w ->inside p (16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in *;pose proof(inside_size _ _ In) as Top;unfold domain_size in Top.
assert(V:w2n (n2w (i*16):word 64)=16*i) by(rewrite small_word;unfold wrap;lia).
destruct(copy_cell p (n2w (i*16)) 8 16 ltac:(rewrite V;exact In) eq_refl eq_refl A B) as [Next _].
rewrite V in Next;replace(16*(i+1)) with (16*i+16) by lia;exact Next.
Qed.
Theorem requests_hash_work F:@fine_budget F statement_steps (function_body guestFn_compute_requests_hash) requests_hash_price.
Proof.
refine(goes_budget F requests_table 30 _ [strlit "arr";strlit "n";strlit "out"] _ (requests_table_ok F) _).
intros vs w L;destruct vs as [|arr [|n [|o [|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k) by(intros ? ? k H _;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=requests_hash_price) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in *;lia).
destruct arr as [[arr]|?|? ?].
all:match goal with
| |- goes _ _ (While _ _) [_;(_,panSem.Val (Word ?c));(_,panSem.Val (Word ?m));(_,panSem.Val (Word ?z));(_,?y);_] _ ?b _ _ _ _=>apply(open_loop (slice_state z y o c m b))
| |- goes _ _ (While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_] _ ?b _ _ _ _=>
apply(open_loop (fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val (Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b)) end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a (i & In & -> & Pay);pose proof(inside_size _ _ In) as Top;unfold domain_size in Top.
assert(Rest:a+slice_step<=requests_hash_price-900) by(unfold requests_hash_price,slice_step in *;unfold after in *;nia).
reduce;split;[apply Hx;unfold after,slice_step in *;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in *;lia).
match goal with A:ordinaryDomain (arr+n2w i*n2w 16)%w,B:ordinaryDomain (arr+(n2w i*n2w 16+n2w 8))%w |- _=>pose proof(next_slice arr i In A B) as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in *;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in *;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az [[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in *;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in *;lia.
Qed.
End Qb1t.

Module QbyB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Definition bloom_marks(p:prog 64):option N:=if block_bloom_mark p then Some bloom_call_price else None.
Section Marked.
Variable marks:prog 64->option N.
Variable symbolic:exp 64->prog 64->option open_cost.
Fixpoint marked_open(env:mlstring->option open_cost)(p:prog 64):option open_cost:=
match marks p with Some n=>Some(static_cost n)|None=>
prefix_open(statement_steps p)(match p with
|Dec _ _ _ q=>marked_open env q
|Seq a b=>sum_open(marked_open env a)(marked_open env b)
|If _ a b=>join_open max_static(marked_open env a)(marked_open env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>sum_open(env f)(marked_open env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(static_cost 0) end) end.
Theorem marked_correct loops prices env callee:(forall g b,quoted_by prices(symbolic g b)(loops g b)) ->(forall f,quoted_by prices(env f)(callee f)) ->
forall p,quoted_by prices(marked_open env p)(region_quote marks loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;cbn[marked_open region_quote];(destruct(marks _)as[n|];[exact(static_quoted prices(Some n))|]);
apply prefix_quoted;try solve[exact(static_quoted prices(Some 0))|apply Loops|apply IH|apply sum_quoted;apply IH|apply max_quoted;apply IH|apply sum_quoted;[apply Calls|apply IH]].
destruct o as [[dst [[tag [key h]]|]]|];try apply Calls;apply sum_quoted;[apply Calls|apply IH].
Qed.
End Marked.

Definition block_known (f:mlstring):=if bool_decide(f=strlit "compute_requests_hash") then Some Qb1t.requests_hash_price else QbuP.block_known f.
Lemma block_known_sound F:@normal_env F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QbuP.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as <-;rewrite QaUj.requests_decl in D;injection D as _ <- _;exact(Qb1t.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(0,[f]) else option_map static_cost(block_known f).
Definition known_env (cost:mlstring->N) f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(cost f) else block_known f.
Definition log_block_price:N:=Eval vm_compute in match marked_open bloom_marks(fun _ _=>Some(0,[loop_name]))known_symbol block_body with Some(n,_)=>n|None=>0 end.
Print log_block_price.
Lemma log_structure:marked_open bloom_marks(fun _ _=>Some(0,[loop_name]))known_symbol block_body=Some(log_block_price,block_sites).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma marked_regions_hold {F}(valid:prog 64->state 64 F->Prop)marks:(forall q n,marks q=Some n ->contextual_budget valid q n) ->forall p,region_checks valid marks p.
Proof.
intro H;fix IH 1;intro p;destruct p;cbn[region_checks];(destruct(marks _)as[n|]eqn:E;[exact(H _ _ E)|]);try exact I;try solve[apply IH|split;apply IH].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.
Lemma loops_checks {F}root(start:state 64 F)loop:forall p,reached_loops root start loop p ->context_checks(reached root start)(fun _=>true)loop p.
Proof.
fix IH 1;intros p;destruct p;cbn [reached_loops context_checks];intro H;split;try reflexivity;
try solve [exact H|apply IH,H|destruct H as [L R];split;apply IH;assumption].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH,H.
Qed.
Local Opaque block_known log_block_price bloom_call_price.
Theorem log_calculation cost:region_quote bloom_marks(fun _ _=>Some(cost loop_name))(known_env cost)block_body=Some(open_value cost(log_block_price,block_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ log_structure).
- intros;apply named_quote.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply static_quoted].
Qed.
Theorem log_block_work(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->reached_budget root start block_bloom_call bloom_call_price ->
block_callees root start cost ->reached_budget root start tx_loop(4+cost loop_name) ->
reached_budget root start block_body(open_value cost(log_block_price,block_sites)).
Proof.
intros root M Bloom Calls Loop.
refine(region_quote_sound bloom_marks(fun _ _=>Some(cost loop_name))(known_env cost)(reached root start)(fun _=>true) _ _ block_body _ _ _(log_calculation cost)).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))block_calls)eqn:H.
+ intros [= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(everywhere_reached root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(block_bloom_mark q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(reached_selected block_bloom_mark _ _ _ _(proj1 M)At Mk)as In;change(List.In q(guest_sites block_bloom_mark QG.entry_call))in In;rewrite block_bloom_sites in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks;unfold block_body,function_body;cbn [guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply some_value' in H;subst extra;exact Loop.
Qed.

Import Qq6 Qrg Qx3 QEz QBM QFU.
Theorem log_block_phase_late d:2<=d ->covered_exit_facts_late d ->phase_ok Block log_block_price.
Proof.
intros Two Exits;refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_bloom_call_late d Two Exits))).
intros input ctxt s0 k(D & Bloom);cbv zeta;intros cost Calls Loop.
unfold start_setup in D.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
exact(log_block_work _ cost M Bloom Calls Loop).
Qed.


Theorem log_block_closed:phase_ok Block log_block_price.
Proof. exact(log_block_phase_late 17 ltac:(lia) (Qb79.covered_exit_facts_hold Qt4.covered_facts QC1.covered_histories)). Qed.
End QbyB.

Module QbPu.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QbfY Qb8P Qcii.
Import QbrR.
Section Free.
Context {a:N} {F:Type}.
Fixpoint ticks_only (p:crepLang.prog a):bool:=match p with
|crepLang.Tick=>true |crepLang.Seq x y=>ticks_only x && ticks_only y |_=>false end.
Definition rebate(p:crepLang.prog a):N:=if ticks_only p then 1 else 0.
Fixpoint free_layer (lower : grader) (p : crepLang.prog a) (s : crepSem.state a F) {struct p} : N :=
match p with
| crepLang.Dec v e q => declaration_price s v e (free_layer lower q)
| crepLang.Seq q r => sequence_price q s (free_layer lower q s-rebate q) (free_layer lower r)
| crepLang.If e q r => edge_price s e q r (free_layer lower q s) (free_layer lower r s)
| crepLang.While e q => loop_grade (free_layer lower q) (lower p) e q s
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade (fuel : nat) : grader :=
match fuel with
| Datatypes.O => free_layer (fun _ _=>0)
| Datatypes.S n => free_layer (free_grade n) end.
Definition free_steps p (s : crepSem.state a F) := free_grade (N.to_nat (crepSem.clock s)) p s.
End Free.
End QbPu.

Module QbVc.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QbfY Qb8P QbrR.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import QbPu.
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint span (p:crepLang.prog a):N:=match p with
|crepLang.Tick=>rate|crepLang.Seq x y=>span x+span y|_=>0 end.
Fixpoint seg (p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => if ticks_only q then seg r post-span q else seg q (seg r post)
| crepLang.If e q r => comparison_cost e + N.max (seg q (post+1)) (seg r (post+1))
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>fee name-rate | Some (_,None)=>(1+fee name+(post-rate)-rate) | Some (_,Some (_,h))=>(3+fee name+N.max (post-rate) (seg h post)-rate) end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.

Fixpoint surplus (p:crepLang.prog a)(post:N):N:=match p with
|crepLang.Tick=>rate-post
|crepLang.Seq x y=>if ticks_only x then span x-seg y post+surplus y post else surplus x (seg y post)
|crepLang.Dec _ _ x=>surplus x post
|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max (cycles q) (cycles r)
| crepLang.While e q => N.max (comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => cycles h
| _=>0 end.
Definition due (r:option(crepSem.result a)) post:N:=match r with None=>post
| Some (crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
invoice name p<=fee name /\ cycles p<=rate.
Lemma ticks_none p (s:crepSem.state a F) r t:ticks_only p=true ->
crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;
rewrite crepSem.evaluate_eqn in E;cbn [crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+ injection E as <- <-;exact(IHp1 _ _ _ L A G).
+ exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as <- _;congruence.
Qed.
Definition segment_bound (g : @grader a F) cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
g p s + due r post + surplus p post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower (crepLang.Call k name es) s + due r post <= seg (crepLang.Call k name es) post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn [free_layer]; unfold call_parts; cbn [seg].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ injection E as <- <-;congruence. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid 0 C loops_p ltac:(lia) body_run body_ok ltac:(intros ->;injection E as <- _;congruence)) as bound.
unfold invoice in base_p.
assert (paid : N.of_nat(entry_fee name)+lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price due] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock due]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u post Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok nt) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma span_run lower p (s:crepSem.state a F) st :
ticks_only p=true ->crepSem.evaluate(p,s)=(None,st) ->
free_layer lower p s=1 /\ rate*(crepSem.clock s-crepSem.clock st)=span p.
Proof.
revert s st;induction p;intros s st T E;try discriminate T;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- cbn[ticks_only] in T;apply Bool.andb_true_iff in T as[L R]. rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,s))as[[v|]m]eqn:A;[discriminate|].
destruct(IHp1 _ _ L A)as[X Y];destruct(IHp2 _ _ R E)as[U V].
cbn[free_layer span];unfold sequence_price,rebate;rewrite A,X,U,L;split;[reflexivity|].
pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
rewrite <-Y,<-V,<-N.mul_add_distr_l;f_equal;lia.
- destruct(crepSem.clock s=?0)eqn:Z;[discriminate|]. apply N.eqb_neq in Z;injection E as <-.
split;[reflexivity|]. change(rate*(crepSem.clock s-(crepSem.clock s-1))=rate).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;apply N.mul_1_r.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post, crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_layer lower p s + due r post + surplus p post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u post C R cap_ok E ok nt;
try solve [cbn [surplus seg free_layer crep_block_ticks];destruct outcome;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock u));lia];
try solve [cbn [surplus];rewrite N.add_0_r;eapply call_segment; eassumption].
all: cbn [surplus seg free_layer cycles] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn [due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn [due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t post C R cap_ok run ok nt). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
unfold rebate.
pose proof (IHp1 _ _ _ (seg p2 post) C ltac:(lia) cap_ok A okay ltac:(intros ->;injection E as <- _;congruence)) as left.
destruct o as [o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros [= ->];injection E as <- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as <- <-;cbn [due] in *;lia. }
destruct(ticks_only p1)eqn:T;[destruct(span_run lower _ _ _ T A)as[One Paid]|].
all: cbn [due] in left; pose proof (crepSem.evaluate_clock _ _ _ _ A); pose proof (crepSem.evaluate_clock _ _ _ _ E).
all:assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize (IHp2 _ _ _ post cs ltac:(lia) ltac:(lia) E ok nt); replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia; rewrite N.mul_add_distr_l; lia.
- unfold edge_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; rewrite E;
[specialize (IHp1 _ _ _ (post+1) C ltac:(lia) cap_ok E ok nt)|specialize (IHp2 _ _ _ (post+1) C ltac:(lia) cap_ok E ok nt)];
destruct outcome as [[| | | | | | ]|];cbn [due] in *;lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|injection E as <- <-;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock s)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [injection E as <- <-;reflexivity || (cbn [due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st rate C ltac:(lia) ltac:(lia) body body_ok ltac:(intros ->;injection E as <- _;congruence)) as body_bound.
assert (paid : comparison_cost e+free_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest due] in *; try solve [injection E as <- <-;cbn [due];lia].
all: pose proof (small (crepLang.While e p) _ _ _ post cs R ltac:(lia) E ok nt) as more;
cbn [seg] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
- destruct (crepSem.clock s=?0) eqn:Z;injection E as <- <-;cbn [due crep_block_ticks].
+ congruence.
+ apply N.eqb_neq in Z. change (crepSem.clock (crepSem.dec_clock s)) with (crepSem.clock s-1).
replace (crepSem.clock s-(crepSem.clock s-1)) with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error -> r<>Some crepSem.TimeOut ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (free_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u post C R cap_ok E ok nt; cbn [free_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok nt. specialize (all (N.to_nat(crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok nt). unfold free_steps; lia.
Qed.
End Segments.
End QbVc.

Module Qa42.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition levy (f:funname):nat:=
if bool_decide(f=strlit "bswap64") then 1%nat else
if bool_decide(f=strlit "st_le32") then 1%nat else
if bool_decide(f=strlit "st_be32") then 1%nat else
if bool_decide(f=strlit "u256_from_word") then 1%nat else
if bool_decide(f=strlit "u256_is_zero") then 1%nat else
if bool_decide(f=strlit "u256_bit") then 0%nat else
if bool_decide(f=strlit "u256_add_carry") then 1%nat else
if bool_decide(f=strlit "u256_add") then 1%nat else
if bool_decide(f=strlit "u256_sub") then 2%nat else
if bool_decide(f=strlit "mul64x64") then 1%nat else
if bool_decide(f=strlit "u256_mul") then 2%nat else
if bool_decide(f=strlit "u256_mul_full") then 4%nat else
if bool_decide(f=strlit "u256_divmod") then 1%nat else
if bool_decide(f=strlit "u256_div") then 1%nat else
if bool_decide(f=strlit "u256_to_be32") then 1%nat else
if bool_decide(f=strlit "sha256_block") then 66%nat else
if bool_decide(f=strlit "sha256_pair") then 107%nat else
if bool_decide(f=strlit "keccak_f1600") then 220%nat else
if bool_decide(f=strlit "htab_item") then 1%nat else
if bool_decide(f=strlit "fp_mul") then 20%nat else
if bool_decide(f=strlit "fp_sqr") then 13%nat else
if bool_decide(f=strlit "mod_half") then 1%nat else
if bool_decide(f=strlit "ec_double") then 1%nat else
if bool_decide(f=strlit "ec_add_affine") then 1%nat else
if bool_decide(f=strlit "lst_push") then 1%nat else
if bool_decide(f=strlit "stack_pop") then 1%nat else
if bool_decide(f=strlit "rmd_f") then 2%nat else
if bool_decide(f=strlit "blake2_g") then 1%nat else
if bool_decide(f=strlit "p256_fp_mul") then 19%nat else
if bool_decide(f=strlit "p256_fp_sqr") then 11%nat else
if bool_decide(f=strlit "p256_ec_double") then 1%nat else
if bool_decide(f=strlit "p256_ec_add_affine") then 1%nat else
if bool_decide(f=strlit "fq_mul") then 35%nat else
if bool_decide(f=strlit "bls_fp_add_raw") then 1%nat else
if bool_decide(f=strlit "bls_fp_sub_raw") then 1%nat else
if bool_decide(f=strlit "bls_fp_add") then 1%nat else
if bool_decide(f=strlit "bls_fp_sub") then 1%nat else
if bool_decide(f=strlit "bls_fp_mul") then 22%nat else
if bool_decide(f=strlit "bls_fp_shr1") then 1%nat else
if bool_decide(f=strlit "bls_fp_half_can") then 1%nat else
if bool_decide(f=strlit "bls_fp_from_be48") then 2%nat else
if bool_decide(f=strlit "fp2_set_one") then 1%nat else
if bool_decide(f=strlit "fp2_add") then 2%nat else
if bool_decide(f=strlit "fp2_mul") then 1%nat else
if bool_decide(f=strlit "fp2_mul_xi") then 1%nat else
if bool_decide(f=strlit "fp2_scale") then 1%nat else
if bool_decide(f=strlit "fp6_sub") then 1%nat else
if bool_decide(f=strlit "g1_add") then 1%nat else
if bool_decide(f=strlit "withdrawal_rlp_len") then 2%nat else
if bool_decide(f=strlit "fn_mul") then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"] then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"] then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"] then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"] then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"] then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"] then 6%nat else
if bool_decide(f=strlit "u256_sub") then 1%nat else
if bool_decide(f=strlit "mul64x64") then 1%nat else
if bool_decide(f=strlit "sha256_block") then 49%nat else
if bool_decide(f=strlit "sha256_pair") then 79%nat else
if bool_decide(f=strlit "keccak_f1600") then 137%nat else
if bool_decide(f=strlit "fp_mul") then 15%nat else
if bool_decide(f=strlit "fp_sqr") then 11%nat else
if bool_decide(f=strlit "blake2_g") then 1%nat else
if bool_decide(f=strlit "p256_fp_mul") then 13%nat else
if bool_decide(f=strlit "p256_fp_sqr") then 7%nat else
if bool_decide(f=strlit "fq_mul") then 27%nat else
if bool_decide(f=strlit "op_dispatch") then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"] then 1%nat else O.
Definition reserve (f:funname) :nat:=
if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"] then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"] then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"] then 3%nat else
if bool_decide(f=strlit "merkleize") then 4%nat else
if bool_decide(f=strlit "compute_jumpdests") then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"] then 1%nat else O.
Fixpoint prefix (n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair (p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a || calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") || calls_pair q
|_=>false end.
Definition cheap(q:prog 64):bool:=match q with
|Seq (Assign _ x _) _=>bool_decide(x=strlit "again")
|Seq (Store (Op _ (Var _ x::_)) _) _=>bool_decide(x=strlit "q")
|Dec x _ _ _=>bool_decide(x=strlit "left")
|_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with
|If _ p r=>short_go p || short_go r
|Assign _ x _=>bool_decide(x=strlit "go")
|_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with
|If e p r=>If e (delay p)(delay r)
|Assign _ _ _=>q
|_=>Seq Tick q end.
Definition later_tick (q:prog 64):prog 64:=match q with
|Seq (If e (panLang.Return v) panLang.Skip) t=>Seq (If e (panLang.Return v) panLang.Skip)(Seq Tick t)
|_=>Seq Tick q end.
Fixpoint late_many (i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q) end.
Definition sparse (l:nat)(q:prog 64):prog 64:=
match l with O=>q|Datatypes.S i=>if short_go q then prefix i (delay q) else late_many l q end.
Definition extra_loop (p:prog 64):bool:=match p with
|Dec x _ _ _=>bool_decide(x=strlit "mid")
|Seq (If _ (panLang.Return _) panLang.Skip) (Seq (If _ (panLang.Return _) panLang.Skip) _)=>true
|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2 && extra_loop q then 3%nat else if Nat.eqb n 1 && extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then (if calls_pair q then 2%nat else O) else n.
Definition settle (p:prog 64):nat:=match p with
|If (Cmp asm.NotEqual (Var Local x) _) _ _=>if bool_decide(x=strlit "result") then 2%nat else O
|If (Cmp asm.Lower (Var Local x) (panLang.Const v)) _ _=>if bool_decide(x=strlit "op") && N.leb(w2n v)96 then 1%nat else O
|Assign Local x (panLang.Const v)=>if bool_decide(x=strlit "adv") && N.eqb (w2n v) 2 then 1%nat else O
|If (Cmp asm.NotEqual (panLang.Load _ (Var Local x)) (panLang.Load _ (Var Local y))) (panLang.Return _) panLang.Skip=>if bool_decide(x=strlit "a") && bool_decide(y=strlit "b") then 2%nat else O
|If (Cmp asm.Equal (Op asm.And (Op asm.Or _::_)) _) _ _=>O
|If (Cmp asm.Equal (Var Local x) (panLang.Const v)) _ _=>
if bool_decide(x=strlit "child") then 1%nat else if bool_decide(x=strlit "result") then 2%nat else if (bool_decide(x=strlit "k") && N.eqb (w2n v) 0) then 2%nat else if (bool_decide(x=strlit "op") && List.existsb (fun k=>N.eqb (w2n v) k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) ||
(bool_decide(x=strlit "n") && (N.eqb (w2n v) 20 || N.eqb (w2n v) 32)) then 1%nat else O
|If _ (Seq (Assign _ x _) _) _=>if bool_decide(x=strlit "adv") then 1%nat else O
|_=>O end.
Fixpoint mark (n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(prefix (settle a) (mark n b))
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(sparse (toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early (strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qa42.

Module Qc8B.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QbPu QbVc.
Import Qa42.
Definition prgs:=List.map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) Qa42.down.
Definition fee_step r (f:funname->N):=
let m:=alist_to_fmap (List.map(fun p=>(fst p,invoice f r (fst p) (snd p)))prgs) in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r (n:nat):funname->N:=match n with O=>fun _=>0 | Datatypes.S k=>fee_step r (fees r k) end.
Definition fee5:=fees 5 26.
Definition entry_ok (f:funname->N) (p:funname * crepLang.prog 64):=
andb (N.leb (invoice f 5 (fst p) (snd p)) (f(fst p))) (N.leb (cycles f 5 (snd p)) 5).
Lemma checked_table:List.forallb (entry_ok fee5) prgs=true /\ fee5 (strlit "main")<=5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate5 : table_rate fee5 5 (FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qa42.down)).
Proof.
intros name ns p H; rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct (ALOOKUP Qa42.down name) as [[args body]|] eqn:L; [|discriminate]. injection H as <- <-.
apply ALOOKUP_In in L.
pose proof (proj1 checked_table) as T.
rewrite List.forallb_forall in T.
specialize (T (name,crep_arith.simp_prog body) (List.in_map (fun f=>(fst f,crep_arith.simp_prog (snd (snd f)))) _ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End Qc8B.

Module Qb1u.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition reserve (f:funname) :nat:=
if bool_decide(f=strlit "merkleize") then 4%nat else
if bool_decide(f=strlit "run_frames") then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"process_general_purpose_requests"] then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"validate_headers";"_decode_witness_node_body";"trie_walk";"sort_elems";"compute_jumpdests";"is_valid_versioned_hashes"] then 1%nat else O.
Fixpoint prefix (n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair (p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a || calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") || calls_pair q
|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then (if calls_pair q then 1%nat else O) else n.
Fixpoint mark (n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(mark n b)
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(prefix (toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=mark(reserve(name f))(body f);fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early (strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qb1u.

Module Qcij.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee (n:funname):nat:=
if bool_decide (n=strlit "sha256_block") then 25%nat else
if bool_decide (n=strlit "sha256_pair") then 43%nat else
if bool_decide (n=strlit "fq_mul") then 8%nat else O.
Fixpoint cticks (k:nat)(p:crepLang.prog a) :=
match k with O=>p | Datatypes.S j=>crepLang.Seq crepLang.Tick (cticks j p) end.
Definition billed (m:fmap funname(list N*crepLang.prog a)):=
FMAP_MAP2 (fun '(name,(ns,p))=>(ns,cticks (entry_fee name) p)) m.
Definition charge (s:crepSem.state a F):=crepSem.set_code (billed (crepSem.code s)) s.
Definition code_rel ctxt m :=crep_to_loopProof.code_rel ctxt (billed m).
Definition rels (s:crepSem.state a F) (t:loopSem.state a F) ctxt l:=
state_rel s t /\ mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel (crepSem.globals s) (globals t) /\ code_rel ctxt (crepSem.code s) (code t) /\
locals_rel ctxt l (crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l :rels s t ctxt l -> crepSem.clock s=clock t.
Proof. intros (S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->
FLOOKUP (billed m) f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval (charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p : crepLang.prog a) (s : crepSem.state a F) budget :=
forall res s1 t ctxt l, crepSem.evaluate (p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck u, ck<=budget /\
evaluate (compile ctxt l p,set_clock (clock t+ck) t)=(nc_res res,u) /\
state_rel s1 u /\ mem_rel (crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel (crepSem.globals s1) (globals u) /\ code_rel ctxt (crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.


Definition atomic {a}(p:crepLang.prog a):Prop:=match p with
| crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False
| _=>True end.
Lemma atom_code {a F} p (s:crepSem.state a F) r u:atomic p ->
crepSem.evaluate(p,s)=(r,u) -> crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn [atomic];intros A E;try contradiction;
rewrite crepSem.evaluate_eqn in E|-*; cbn [crepSem.evaluate_body] in E|-*;
rewrite ?eval_charge;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn [charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as <- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation (p:crepLang.prog a) b : crep_block_ticks p=Some b ->
atomic p -> forall s:crepSem.state a F, simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct (Qbco.source_block_simulation p b P (charge s) r (charge u) t ctx l
(atom_code _ _ _ _ A E) ok R) as (k&v&B&T&S&M&G&C&Post).
exists k,v;repeat (split;[assumption|]);destruct r as [[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval : forall (s:crepSem.state a F) (e : crepLang.exp a) v t ctxt tmp l p le ntmp nl,
crepSem.eval s e = SOME v /\
state_rel s t /\ mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel (crepSem.globals s) (globals t) /\
code_rel ctxt (crepSem.code s) (code t) /\
locals_rel ctxt l (crepSem.locals s) (locals t) /\
compile_exp ctxt tmp l e = (p, (le, (ntmp, nl))) /\
vmax ctxt < tmp ->
exists ck st, evaluate (nested_seq p, set_clock (clock t + ck) t) = (NONE, st) /\
eval st le = SOME (wlab_wloc v) /\
state_rel s st /\ mem_rel (crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
globals_rel (crepSem.globals s) (globals st) /\
code_rel ctxt (crepSem.code s) (code st) /\
locals_rel ctxt nl (crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval (charge s) e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End Qcij.

Module QdNK.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import Qcij.
Lemma expression_clock_witness {a F} ps price (s : crepSem.state a F) t ctxt l ck st :
line_delta ps=Some price -> rels s t ctxt l ->
evaluate (nested_seq ps,set_clock (clock t+ck) t)=(None,st) ->
crepSem.clock s=clock st -> ck=price.
Proof. exact(QaA0.expression_clock_witness ps price (charge s) t ctxt l ck st). Qed.
Section Grades.
Context {a : N} {F : Type}.

Theorem sequence_simulation (c1 c2:crepLang.prog a) (s:crepSem.state a F) m n :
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
Section Grades.
Context {a : N} {F : Type}.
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
Section Grades.
Context {a : N} {F : Type}.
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
Section WhilePrice.
Context {a : N} {F : Type}.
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
+  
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
+  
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
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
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
*  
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
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct (next ltac:(auto) res s1 t2 ctxt l H Hne (conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
as (ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists (ck1 + (ck2 + ck3)), t3. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq.
assert (Hnt0 : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn [cut_res IS_SOME]. cbv beta iota zeta.
cbn [compile] in T3. rewrite C in T3. exact T3. }
repeat (split; [assumption|]). exact P3.
-  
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
End QdNK.

Module QdNL.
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

Import QaA0.

Import QaCg.
Import Qbco.
Local Open Scope fmap_scope.
Import Qbcs Qcij.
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
Lemma pay_body ctx live (p:crepLang.prog a) k (t:loopSem.state a F) n q u:
evaluate(compile ctx live p,set_clock n t)=(q,u) ->
evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn [cticks compile];rewrite evaluate_eqn;cbn [evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn [evaluate_body clock set_clock].
rewrite (proj2(N.eqb_neq (n+N.of_nat (Datatypes.S k)) 0) ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn [clock set_clock].
replace (n+N.of_nat (Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation (s : crepSem.state a F) caltyp fname argexps callee handler :
(forall p st, call_entry s fname argexps p st -> simulation_within p st callee) ->
(forall rts eid ph p st u, caltyp=Some (rts,Some (eid,ph)) -> call_entry s fname argexps p st ->
crepSem.evaluate (p,st)=(Some (crepSem.Exception eid),u) ->
simulation_within ph (crepSem.set_locals (crepSem.locals s) u) handler) ->
simulation_within (crepLang.Call caltyp fname argexps) s
(comparisons argexps + (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) + callee + call_exit_price caltyp handler).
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
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct (proj2 R4 fname ns _ Ebill) as (loc & len & Hf & Hlen & _).
apply N.eqb_eq in Elen.
cbn [compile].
destruct (compile_exps ctxt (vmax ctxt + 1) l argexps) as [p [les [tmp nl]]] eqn:C.
destruct (call_args (charge s) t ctxt l argexps args p les tmp nl Hr0 (eq_trans (f_equal (fun e=>OPT_MMAP e argexps) (eval_charge s)) Ea) C)
as (ck1 & st2 & Eargs & Hgv & S1 & S2 & S3 & S4 & S5 & Hlles).
change (state_rel s st2) in S1.
change (code_rel ctxt (crepSem.code s) (code st2)) in S4.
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
set (body := ocompile nctxt (list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert (Hlns : LENGTH lns = len) by (unfold lns; apply LENGTH_GENLIST_c).
assert (Hcode2 : lookup loc (code st2) = SOME (lns, body)).
{ destruct (proj2 S4 fname ns _ Ebill) as (loc' & len' & Hf' & Hlen' & Hlook').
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
{  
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
destruct (call_preserve_state_code_locals_rel ns lns args (charge s) st2 ctxt l fname argexps (cticks(entry_fee fname)prog) loc
(conj Edn (conj Hdl (conj HL1 (conj HL2
(conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj Ebill (conj Hf' (eq_trans (f_equal (fun e=>MAP e argexps) (eval_charge s)) Hm)))))))))))))
as (C1 & C2 & C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert (Hrbne : rb <> SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as <- _. congruence. }
assert (entered : call_entry s fname argexps prog sb).
{ exists args,ns; repeat (split; [assumption|]); reflexivity. }
destruct (proj2 (execution_price prog sb callee) (child prog sb entered) rb stb tb nctxt (list_to_num_set lns)
Eb Hrbne Hrb) as (raw & q & t1 & B2 & T0 & Q1 & Q2 & Q3 & Q4 & Eq & P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt (list_to_num_set lns) (cticks(entry_fee fname)prog),
set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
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
-  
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
-  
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
-  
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
-  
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
End QdNL.

Module Qc8C.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import Qcij QdNK QdNL.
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
| crepLang.Call k name es => let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc
| _ => match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade (fuel : nat) : grader :=
match fuel with
| Datatypes.O => grade_layer (fun _ _=>0)
| Datatypes.S n => grade_layer (execution_grade n) end.
Definition crep_steps p (s : crepSem.state a F) := execution_grade (N.to_nat (crepSem.clock s)) p s.
Lemma call_grade_sound (lower : grader) s k name es :
(forall p st, crepSem.clock st<crepSem.clock s -> simulation_within p st (lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within (crepLang.Call k name es) s (comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+call_exit_price k hc).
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
try solve [apply source_block_simulation; [reflexivity|exact Logic.I]]; cbn [grade_layer].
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
End Qc8C.

Module QdNM.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import Qcij Qc8C.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a : N}.
Variable fee : funname -> N.
Variable rate : N.
Fixpoint seg (p:crepLang.prog a) (post:N) : N :=
match p with
| crepLang.Tick => 1+(post-rate)
| crepLang.Dec _ e q => comparison_cost e + seg q post
| crepLang.Seq q r => seg q (seg r post)
| crepLang.If e q r => comparison_cost e + N.max (seg q post) (seg r post) + 1
| crepLang.While e q => comparison_cost e + 2 + N.max rate post
| crepLang.Call k name es => comparisons es + match k with
| None=>(N.of_nat(entry_fee name)+fee name)-rate | Some (_,None)=>1+((N.of_nat(entry_fee name)+fee name)+(post-rate)-rate) | Some (_,Some (_,h))=>3+((N.of_nat(entry_fee name)+fee name)+N.max (post-rate) (seg h post)-rate) end
| crepLang.Return es => comparisons es + rate
| crepLang.Raise _ => 0
| crepLang.Break _ | crepLang.Continue _ => rate
| _ => (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles (p : crepLang.prog a) : N :=
match p with
| crepLang.Dec _ _ q => cycles q
| crepLang.Seq q r | crepLang.If _ q r => N.max (cycles q) (cycles r)
| crepLang.While e q => N.max (comparison_cost e+seg q rate-rate) (cycles q)
| crepLang.Call (Some (_,Some (_,h))) _ _ => cycles h
| _=>0 end.
Definition due (r:option(crepSem.result a)) post:N:=match r with None=>post
| Some (crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate | _=>0 end.
Context {F : Type}.
Variable code0 : fmap funname (list N * crepLang.prog a).
Definition table_rate := forall name ns p, FLOOKUP code0 name=Some (ns,p) ->
seg p 0<=fee name /\ cycles p<=rate.
Definition segment_bound (g : @grader a F) cap := forall p s r u post,
crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s < cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
g p s + due r post <= seg p post + rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post :
table_rate -> segment_bound lower cap -> crepSem.code s=code0 -> cycles (crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap -> crepSem.evaluate (crepLang.Call k name es,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower (crepLang.Call k name es) s + due r post <= seg (crepLang.Call k name es) post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn [grade_layer]; unfold call_parts; cbn [seg].
rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E.
destruct (OPT_MMAP (crepSem.eval s) es) as [args|] eqn:args_ok; [|injection E as <- _; congruence].
unfold crepSem.lookup_code in E.
destruct (FLOOKUP (crepSem.code s) name) as [[ns p]|] eqn:L; [|injection E as <- _; congruence].
destruct (andb _ _) eqn:valid; [|injection E as <- _; congruence].
cbv beta iota in E; rewrite ?crepSem.fix_clock_evaluate in E.
destruct (match k with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end) eqn:ret_ok; [injection E as <- _; congruence|].
destruct (crepSem.clock s=?0) eqn:fuel.
{ injection E as <- <-;destruct k as [[vs [[eid h]|]]|]; cbn [call_exit_price due];generalize (rate*(crepSem.clock s-crepSem.clock (crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set (sb:=crepSem.set_locals (FEMPTY |++ ZIP(ns,args)) (crepSem.dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in E. destruct (crepSem.evaluate (p,sb)) as [br mid] eqn:body_run.
assert (body_ok : br<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
rewrite C in L; destruct (tab _ _ _ L) as [base_p loops_p].
assert (clock_b : crepSem.clock sb=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body_run) as monotone.
pose proof (small p sb br mid 0 C loops_p ltac:(lia) body_run body_ok) as bound.
assert (paid : lower p sb + due br 0 + rate <= fee name + rate*(crepSem.clock s-crepSem.clock mid)).
{ replace (crepSem.clock s-crepSem.clock mid) with (1+(crepSem.clock sb-crepSem.clock mid)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
destruct br as [[ | | n | n | vs | eid | f]|]; try (injection E as <- _; congruence).
all: destruct k as [[rts [[tag h]|]]|]; cbn [call_exit_price due] in *.
all: repeat match type of E with context [if ?test then _ else _] => destruct test eqn:? in E |- * end.
all: repeat match type of E with context [match OPT_MMAP ?f ?xs with _=>_ end] => destruct (OPT_MMAP f xs) eqn:? in E |- * end.
all: try solve [injection E as <- _; congruence].
all: try solve [injection E as <- <-; cbn [crepSem.empty_locals crepSem.set_locals crepSem.clock due]; lia].
set (sh:=crepSem.set_locals (crepSem.locals s) mid) in *.
assert (Cmid : crepSem.code sh=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof (small h sh r u post Cmid loop_ok ltac:(change (crepSem.clock mid<cap); lia) E ok) as bound_h.
pose proof (crepSem.evaluate_clock _ _ _ _ E) as left_h.
change (crepSem.clock sh) with (crepSem.clock mid) in *.
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
Qed.
Lemma layer_segment lower cap : table_rate -> segment_bound lower cap ->
forall p s r u post, crepSem.code s=code0 -> cycles p<=rate -> crepSem.clock s<=cap ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
grade_layer lower p s + due r post <= seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind; intros s outcome u post C R cap_ok E ok;
try solve [cbn [seg grade_layer crep_block_ticks];destruct outcome;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock u));lia];
try solve [eapply call_segment; eassumption].
all: cbn [seg grade_layer cycles] in *; rewrite crepSem.evaluate_eqn in E; cbn [crepSem.evaluate_body] in E;
rewrite ?crepSem.fcl_evaluate in E.
all: try solve [repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn [due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;
injection E as <- _;cbn [due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold declaration_price. destruct (crepSem.eval s e) as [w|]; [|injection E as <- _; congruence].
set (st:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s) in *.
destruct (crepSem.evaluate (p,st)) as [x t] eqn:run. injection E as <- <-.
specialize (IHp st x t post C R cap_ok run ok). change (crepSem.clock st) with (crepSem.clock s) in IHp.
cbn [crepSem.clock crepSem.set_locals]; lia.
- unfold sequence_price. destruct (crepSem.evaluate (p1,s)) as [o st] eqn:A.
assert (okay : o<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
pose proof (IHp1 _ _ _ (seg p2 post) C ltac:(lia) cap_ok A okay) as left.
destruct o as [o|]; [destruct o;injection E as <- <-;cbn [due] in *; lia|]. cbn [due] in left.
pose proof (crepSem.evaluate_clock _ _ _ _ A).
pose proof (crepSem.evaluate_clock _ _ _ _ E).
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize (IHp2 _ _ _ post cs ltac:(lia) ltac:(lia) E ok). replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia.
rewrite N.mul_add_distr_l; lia.
- unfold branch_price. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:T; [specialize (IHp1 _ _ _ post C ltac:(lia) cap_ok E ok)|specialize (IHp2 _ _ _ post C ltac:(lia) cap_ok E ok)]; lia.
- unfold loop_grade. destruct (crepSem.eval s e) as [[w]|]; [|injection E as <- _; congruence].
destruct (negb _) eqn:guard; [|injection E as <- <-;cbn [due];generalize (rate*(crepSem.clock s-crepSem.clock s)); lia].
destruct (crepSem.clock s=?0) eqn:fuel; [injection E as <- <-;reflexivity || (cbn [due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set (entry:=crepSem.dec_clock s) in *.
destruct (crepSem.evaluate (p,entry)) as [x st] eqn:body.
assert (body_ok : x<>Some crepSem.Error) by (intros ->; injection E as <- _; congruence).
assert (entry_clock : crepSem.clock entry=crepSem.clock s-1) by reflexivity.
pose proof (crepSem.evaluate_clock _ _ _ _ body) as monotone.
pose proof (IHp entry x st rate C ltac:(lia) ltac:(lia) body body_ok) as body_bound.
assert (paid : comparison_cost e+grade_layer lower p entry + due x rate <= rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace (crepSem.clock s-crepSem.clock st) with (1+(crepSem.clock entry-crepSem.clock st)) by lia.
rewrite N.mul_add_distr_l,N.mul_1_r; lia. }
assert (cs : crepSem.code st=code0) by (rewrite <-C; exact (crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as [[ | | [|j] | [|j] | | | ]|]; cbn [loop_rest due] in *; try solve [injection E as <- <-;cbn [due];lia].
all: pose proof (small (crepLang.While e p) _ _ _ post cs R ltac:(lia) E ok) as more;
cbn [seg] in more; pose proof (crepSem.evaluate_clock _ _ _ _ E) as monotone2;
replace (crepSem.clock s-crepSem.clock u) with ((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u)) by lia;
rewrite N.mul_add_distr_l; lia.
- destruct (crepSem.clock s=?0) eqn:Z;injection E as <- <-;cbn [due crep_block_ticks].
+ generalize(rate*(crepSem.clock s-crepSem.clock (crepSem.empty_locals s)));lia.
+ apply N.eqb_neq in Z. change (crepSem.clock (crepSem.dec_clock s)) with (crepSem.clock s-1).
replace (crepSem.clock s-(crepSem.clock s-1)) with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem crep_steps_bound : table_rate -> forall p (s : crepSem.state a F) r u, crepSem.code s=code0 -> cycles p<=rate ->
crepSem.evaluate (p,s)=(r,u) -> r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert (all : forall n, segment_bound (execution_grade n) (N.of_nat (Datatypes.S n))).
{ induction n as [|n IH]; intros p s r u post C R cap_ok E ok; cbn [execution_grade].
- eapply (layer_segment _ 0 tab); try eassumption; [intros p0 st rr t H1 H2 H3; lia|lia].
- eapply (layer_segment _ _ tab IH); try eassumption; lia. }
intros p s r u C R E ok. specialize (all (N.to_nat(crepSem.clock s)) p s r u 0 C R ltac:(lia) E ok). unfold crep_steps; lia.
Qed.
End Segments.
End QdNM.

Module Qb1v.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr Qcij Qc8C QdNM.
Import Qb1u.
Definition join (x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with
| crepLang.Dec n e q=>crepLang.Dec n e (erase q)
| crepLang.Seq x y=>join (erase x) (erase y)
| crepLang.If e x y=>crepLang.If e (erase x) (erase y)
| crepLang.While e q=>crepLang.While e (erase q)
| crepLang.Call(Some(v,Some(k,q))) f es=>crepLang.Call(Some(v,Some(k,erase q))) f es
| _=>p end.
End Qb1v.

Module Qb8Q.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QbPu QbVc.
Import Qb1u.
Import Qb1v QbaI.
Import crepSem.
Local Opaque crepSem.evaluate.
Section Transport.
Context {F:Type}.
Definition stripped (s:crepSem.state 64 F) k :=
set_clock k (set_code (FMAP_MAP2 (fun '(_,(ns,p))=>(ns,erase p)) (code s)) s).
Definition follows (g h:@grader 64 F) p (s:crepSem.state 64 F) :=
forall r t k, crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut -> clock s<=k ->
exists l,clock t<=l /\ crepSem.evaluate(erase p,stripped s k)=(r,stripped t l) /\
h (erase p) (stripped s k)<=g p s.
Lemma tick_tree (p:crepLang.prog 64):ticks_only p=true->erase p=crepLang.Tick.
Proof.
induction p;cbn[ticks_only];intro H;try discriminate;try reflexivity.
apply Bool.andb_true_iff in H as[L R]. cbn[erase];rewrite IHp1,IHp2 by assumption;reflexivity.
Qed.
Lemma follows_seq g h (s:crepSem.state 64 F) p q :
follows (free_layer g) (grade_layer h) p s ->
(forall m,crepSem.evaluate(p,s)=(None,m)->follows (free_layer g) (grade_layer h) q m) ->
follows (free_layer g) (grade_layer h) (crepLang.Seq p q) s.
Proof.
intros P Q r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn [crepSem.evaluate_body] in Run;rewrite crepSem.fcl_evaluate in Run.
cbn [erase grade_layer free_layer];unfold sequence_price.
destruct(crepSem.evaluate(p,s))as[a m]eqn:A.
destruct(P a m k A ltac:(intro T;rewrite T in Run;injection Run as <- _;contradiction) ltac:(intro T;rewrite T in Run;injection Run as <- _;contradiction) Le)as(j & J & B & C).
unfold join;remember (erase p) as x in B,C|-*.
assert(No:x<>crepLang.Tick ->rebate p=0).
{ intro N;unfold rebate;destruct(ticks_only p)eqn:T;[exfalso;apply N;rewrite Heqx;now apply tick_tree|reflexivity]. }
destruct a as[r0|].
- injection Run as <- <-. exists j;split;[exact J|].
assert(N:x<>crepLang.Tick).
{ intros ->;rewrite crepSem.evaluate_eqn in B;cbn [crepSem.evaluate_body] in B.
destruct (_=?0);[injection B as <- _;contradiction|discriminate]. }
destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z;rewrite No by exact N;destruct x;try congruence; (split;[exact B|lia]). }
replace (match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x (erase q) end end) with (crepLang.Seq x (erase q)) by (destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn [crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;reflexivity|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
- destruct(Q m eq_refl r t j Run Good Nt J)as(l & L & D & E).

destruct(classic(x=crepLang.Tick))as[->|N].
+ rewrite crepSem.evaluate_eqn in B;cbn [crepSem.evaluate_body] in B.
destruct(_=?0);[discriminate|]. apply (f_equal snd) in B;cbn [snd] in B.
assert(Eq:stripped s k=stripped m k).
{ change (set_clock k (dec_clock(stripped s k))=set_clock k (stripped m j)).
now rewrite B. }
destruct(Q m eq_refl r t k Run Good Nt ltac:(pose proof(crepSem.evaluate_clock _ _ _ _ A);lia)) as(l' & L' & D' & E').
exists l';split;[exact L'|]. rewrite Eq;split;[exact D'|lia].
+ destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z in D|-*;rewrite crepSem.evaluate_eqn in D;cbn [crepSem.evaluate_body]in D.
destruct(_=?0);[injection D as <- _;contradiction|].
assert(U:r=None)by exact(eq_sym(f_equal (@fst _ _) D));subst r.
assert(Eq:stripped m j=stripped t j).
{ change(set_clock j (dec_clock(stripped m j))=set_clock j (stripped t l)).
apply (f_equal snd) in D;cbn [snd] in D;now rewrite D. }
exists j;split;[pose proof(crepSem.evaluate_clock _ _ _ _ Run);lia|].
rewrite No by exact N;rewrite <-Eq;destruct x;try congruence; (split;[exact B|lia]). }
exists l;split;[exact L|]. replace (match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x (erase q) end end) with (crepLang.Seq x (erase q)) by (destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn [crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;exact D|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
Qed.
End Transport.
End Qb8Q.

Module Qct3.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY Qb8P QbrR QbPu QbVc.
Import Qb1u.
Import Qb1v QbaI.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb8Q Qbcp Qbcq Qbcr.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma eval_stripped (s:crepSem.state 64 F) k:eval (stripped s k)=eval s.
Proof. unfold stripped;rewrite crepProps.eval_set_clock,crepProps.eval_set_code;reflexivity. Qed.
Lemma follows_if g h (s:crepSem.state 64 F) e p q :
follows (free_layer g) (grade_layer h) p s ->
follows (free_layer g) (grade_layer h) q s ->
follows (free_layer g) (grade_layer h) (crepLang.If e p q) s.
Proof.
intros P Q r t k Run Good Nt Le;cbn [erase grade_layer free_layer];unfold edge_price.
rewrite crepSem.evaluate_eqn in Run|-*;cbn [crepSem.evaluate_body] in Run|-*;rewrite eval_stripped.
destruct(eval s e)as[[w]|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l & L & E & D);exists l;repeat split;try assumption;rewrite E,Run;lia.
- destruct(Q r t k Run Good Nt Le)as(l & L & E & D);exists l;repeat split;try assumption;rewrite E,Run;lia.
Qed.
Lemma follows_dec g h (s:crepSem.state 64 F) v e p :
(forall w,eval s e=Some w -> follows (free_layer g) (grade_layer h) p (set_locals(locals s |+ (v,w)) s)) ->
follows (free_layer g) (grade_layer h) (crepLang.Dec v e p) s.
Proof.
intros P r t k Run Good Nt Le;cbn [erase grade_layer free_layer];unfold declaration_price.
rewrite crepSem.evaluate_eqn in Run|-*;cbn [crepSem.evaluate_body] in Run|-*;rewrite eval_stripped.
destruct(eval s e)as[w|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
set (x:=set_locals(locals s |+ (v,w)) s) in *.
destruct(crepSem.evaluate (p,x))as[a u]eqn:A.
pose proof(f_equal fst Run)as R;cbn [fst] in R;subst a.
apply (f_equal snd) in Run;cbn [snd] in Run;subst t.
destruct(P w eq_refl r u k A Good Nt Le)as(l & L & E & D).
exists l;split;[exact L|].
change (set_locals(locals(stripped s k) |+ (v,w)) (stripped s k)) with (stripped x k).
fold x in E,D. rewrite E;split;[reflexivity|lia].
Qed.
End Transport.
End Qct3.

Module QcKA.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QbPu QbVc.
Import Qb1u.
Import Qb1v QbaI.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb8Q Qbcp Qbcq Qbcr.
Local Open Scope fmap_scope.
Import Qct3.
Section Transport.
Context {F:Type}.
Lemma follows_while g h (s:crepSem.state 64 F) e p :
follows (free_layer g) (grade_layer h) p (dec_clock s) ->
(forall m,clock m<clock s -> follows g h (crepLang.While e p) m) ->
follows (free_layer g) (grade_layer h) (crepLang.While e p) s.
Proof.
intros P Q r t k Run Good Nt Le;cbn [erase grade_layer free_layer];unfold loop_grade.
rewrite crepSem.evaluate_eqn in Run|-*;cbn [crepSem.evaluate_body] in Run|-*;rewrite ?crepSem.fcl_evaluate in Run|-*;rewrite eval_stripped.
destruct(eval s e)as[[w]|];[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _);[|injection Run as <- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(clock s=?0)eqn:Z;[injection Run as <- _;contradiction|apply N.eqb_neq in Z].
change (clock(stripped s k)) with k;rewrite (proj2(N.eqb_neq k 0) ltac:(lia)).
change (dec_clock(stripped s k)) with (stripped (dec_clock s) (k-1)).
destruct(crepSem.evaluate(p,dec_clock s))as[a m]eqn:A.
assert(Ok:a<>Some crepSem.TimeOut)by(intros ->;injection Run as <- _;contradiction).
assert(Cs:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m (k-1) A ltac:(intros ->;injection Run as <- _;contradiction) Ok ltac:(lia))as(j&J&B&C);rewrite B.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
destruct a as [[ | | [|i] | [|i] | | | ]|];cbn [loop_rest] in *;
try solve[injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:destruct(Q m ltac:(lia) r t j Run Good Nt J)as(l&L&D&E);cbn[erase] in D,E;
exists l;split;[exact L|split;[exact D|lia]].
Qed.
End Transport.
End QcKA.

Module QdNN.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QbPu QbVc.
Import Qb1u.
Import Qb1v QbaI.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb8Q Qct3 QcKA Qbcs Qbcp Qbcq Qbcr.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma follows_call g h (s:crepSem.state 64 F) kind name es :
(forall p m,clock m<clock s -> follows g h p m) ->
follows (free_layer g) (grade_layer h) (crepLang.Call kind name es) s.
Proof.
intros IH r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn [crepSem.evaluate_body] in Run.
cbn [grade_layer free_layer];unfold call_parts.
destruct(OPT_MMAP(eval s) es)as[args|]eqn:A;[|injection Run as <- _;contradiction].
unfold lookup_code in Run.
destruct(FLOOKUP(code s)name)as[[ns p]|]eqn:L;[|injection Run as <- _;contradiction].
destruct(andb _ _)eqn:V;[|injection Run as <- _;contradiction].
destruct(match kind with None=>false|Some (rts,_)=>negb (ALL_DISTINCT rts) end)eqn:K;[injection Run as <- _;contradiction|].
destruct(clock s=?0)eqn:Z;[injection Run as <- _;contradiction|apply N.eqb_neq in Z].
set(x:=set_locals(FEMPTY |++ ZIP(ns,args))(dec_clock s)) in *.
rewrite crepSem.fcl_evaluate in Run.
destruct(crepSem.evaluate(p,x))as[a m]eqn:P.
assert(X:clock x=clock s-1)by reflexivity.
destruct(IH p x ltac:(lia) a m (k-1) P ltac:(intros ->;injection Run as <- _;contradiction)
ltac:(intros ->;injection Run as <- _;contradiction) ltac:(lia))as(j&J&B&C).
pose proof(crepSem.evaluate_clock _ _ _ _ P).
assert(L':FLOOKUP(code(stripped s k)) name=Some(ns,erase p)).
{ unfold stripped;cbn [code set_clock set_code];rewrite FLOOKUP_FMAP_MAP2,L;reflexivity. }
destruct kind as[[rts [[tag q]|]]|];cbn [erase grade_layer free_layer] in *;unfold call_parts;
rewrite crepSem.evaluate_eqn;cbn [crepSem.evaluate_body] in *;rewrite eval_stripped,A;unfold lookup_code;rewrite L',V;
cbn beta iota in *;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;
change (set_locals(FEMPTY |++ ZIP(ns,args))(dec_clock(stripped s k))) with (stripped x (k-1));rewrite B.
all:destruct a as[[ | | n | n | vs | eid | f]|];cbn[call_exit_price] in *;try solve[injection Run as <- _;contradiction].
all:try solve[repeat match type of Run with context[if ?b then _ else _]=>destruct b end;
injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:change(locals(stripped s k))with(locals s).
all:try solve[destruct(negb(LENGTH vs =? LENGTH rts));[injection Run as <- _;contradiction|];
destruct(OPT_MMAP (FLOOKUP(locals s)) rts);[injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]|injection Run as <- _;contradiction]].
destruct(bool_decide(eid=tag));[|injection Run as <- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
set(z:=set_locals(locals s)m) in *.
destruct(IH q z ltac:(change(clock z)with(clock m);lia) r t j Run Good Nt J)as(l&L0&D&E).
change(set_locals(locals s)(stripped m j))with(stripped z j).
exists l;split;[exact L0|split;[exact D|lia]].
Qed.
End Transport.
End QdNN.

Module QdNO.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QbPu QbVc.
Import Qb1u.
Import Qb1v QbaI.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb8Q Qct3 QcKA Qbcs Qbcp Qbcq Qbcr.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma follows_atom g h (s:crepSem.state 64 F) p:atomic p ->
follows (free_layer g) (grade_layer h) p s.
Proof.
destruct p;cbn [atomic];intros At r t k E Good Nt Le;try contradiction;
cbn [erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*; cbn [crepSem.evaluate_body] in E|-*;
rewrite ?eval_stripped;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn [stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as <- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];
try solve[injection E as <- _;contradiction].
injection E as <- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End QdNO.

Module QdNP.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR QbPu QbVc.
Import Qb1u.
Import Qb1v QbaI.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qb8Q Qct3 QcKA Qbcs Qbcp Qbcq Qbcr.
Local Open Scope fmap_scope.
Import QdNN QdNO.
Section Transport.
Context {F:Type}.
Lemma follows_layer g h cap:
(forall p (s:crepSem.state 64 F), clock s<cap -> follows g h p s) ->
forall p (s:crepSem.state 64 F), clock s<=cap -> follows (free_layer g) (grade_layer h) p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;
try solve[apply follows_atom;exact Logic.I];try solve[apply follows_call;intros;apply IH;lia].
- apply follows_dec;intros;apply IHp;exact Le.
- apply follows_seq;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply follows_if;[apply IHp1|apply IHp2];assumption.
- apply follows_while.
+ apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+ intros;apply IH;lia.
Qed.
Lemma follows_fuel n p (s:crepSem.state 64 F):clock s<=N.of_nat n ->
follows (free_grade n) (execution_grade n) p s.
Proof.
revert p s;induction n;intros p s L;cbn [execution_grade free_grade].
- apply(follows_layer _ _ 0);[intros;lia|exact L].
- apply(follows_layer _ _ (N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem erase_grade p (s:crepSem.state 64 F) r t:
crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
exists l,clock t<=l /\ crepSem.evaluate(erase p,stripped s (clock s))=(r,stripped t l) /\
crep_steps (erase p) (stripped s (clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(follows_fuel (N.to_nat(clock s)) p s ltac:(lia) r t (clock s) E Good Nt (N.le_refl _)).
Qed.
End Transport.
End QdNP.

Module Qc8D.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY QbrR.
Import Qa42.
Import Qc8B Qb8Q QcKx QdNP.
Import QbPu QbVc Qb1v.
Definition local_initial input mem:=crepSem.set_code(alist_to_fmap Qa42.down)(guest_crep_initial input mem).
Definition proc64 := (funname*(list N*crepLang.prog 64))%type.
Definition map_body (f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=
List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition code_body (f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=
FMAP_MAP2 (fun '(_,(ns,p))=>(ns,f p))m.
Lemma code_body_map f l:code_body f (alist_to_fmap l)=alist_to_fmap(map_body f l).
Proof.
apply fmap_ext;intro name;unfold code_body,map_body;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn [ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma priced_clean:map_body erase(map_body crep_arith.simp_prog Qa42.down)=
map_body crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl (map_body crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque Qa42.down FrontendCrep.crep guest_crep_initial alist_to_fmap FMAP_MAP2.
Lemma strip_generic {F} (s:crepSem.state 64 F) k c :
code_body erase(code_body crep_arith.simp_prog c)=code_body crep_arith.simp_prog (crepSem.code s) ->
stripped (priced_crep_state(crepSem.set_clock k(crepSem.set_code c s))) k=
priced_crep_state(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal (fun d=>crepSem.set_code d (crepSem.set_clock k s)) C).
Qed.
Lemma local_initial_strip input mem k:
stripped (priced_crep_state(crepSem.set_clock k(local_initial input mem))) k=
priced_crep_state(crepSem.set_clock k(guest_crep_initial input mem)).
Proof.
assert(C:code_body erase(code_body crep_arith.simp_prog(alist_to_fmap Qa42.down))=
code_body crep_arith.simp_prog (crepSem.code(guest_crep_initial input mem))).
{ rewrite guest_crep_code,!code_body_map,priced_clean;reflexivity. }
unfold local_initial. apply strip_generic. exact C.
Qed.
Theorem local_grade_bound input mem k r u :
crepSem.evaluate (crepLang.Call None (strlit "main") [],crepSem.set_clock k (local_initial input mem))=(r,u) ->
r<>Some crepSem.Error -> r<>Some crepSem.TimeOut -> guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set (s:=crepSem.set_clock k (local_initial input mem)) in *.
pose proof (crep_arithProof.simp_prog_correct _ _ _ _ E ok) as run.
change (crepSem.evaluate (crepLang.Call None (strlit "main") [],priced_crep_state s)=(r,priced_crep_state u)) in run.
pose proof (free_steps_bound fee5 5 _ rate5 (crepLang.Call None (strlit "main") []) (priced_crep_state s) r (priced_crep_state u)) as B.
assert (C:crepSem.code (priced_crep_state s)=FMAP_MAP2 (fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qa42.down)).
{ reflexivity. }
specialize (B C (N.le_0_l _) run ok Nt).
assert (Z:seg fee5 5 (crepLang.Call (a:=64) None (strlit "main") []) 0 = 0).
{ change (0+(fee5 (strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact (proj2 Qc8B.checked_table). }
rewrite Z,N.add_0_l in B. destruct(erase_grade _ _ _ _ run ok Nt)as(l&_&_&Bound).
change (crepSem.clock(priced_crep_state s)) with k in Bound;unfold s in Bound;rewrite local_initial_strip in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End Qc8D.

Module Qc8E.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbtA Qb5Q.
Import QctU Qc8k Qct2 QbfY QbrR QcKx.
Import Qc8A Qc8D.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import Qpc.
Import Qbj0 Qb1s QcKy.
Definition local_runs cap:=forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out ->
exists q v, crepSem.evaluate(crepLang.Call None (strlit "main") [],
crepSem.set_clock (SUC cap) (local_initial input installed_pan_memory))=(q,v) /\
q<>Some crepSem.Error /\ q<>Some crepSem.TimeOut.
Import Qbj0 Qb1s QcKy.
Lemma charged_inputs cap :covered_clock cap -> local_runs cap -> loop_inputs (6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(local_grade_bound _ _ _ _ _ E O Nt) as grade.
destruct (loop_run_at_clock input installed_pan_memory target_mem out events cap base installed_pan_agreement T price src)
as (extra & r & u & bound & run & outcome & trace).
exists (SUC cap+extra),r,u. split; [clear -bound grade; cbn zeta in *; lia|auto].
Qed.


Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import QUm Qbf2.
Import GasLimit.
Import Submission.
Import Qpc.
End Qc8E.

Module Qc8F.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.

Import QOZ.
Local Opaque evaluate.
Definition inc_by_one (x:varname):exp 64:=Op asm.Add [Var Local x;panLang.Const(n2w 1)].
Definition is_inc (x:varname)(e:exp 64):bool:=match e with
|Op asm.Add [Var Local y;panLang.Const k]=>bool_decide(x=y) && bool_decide(k=n2w 1)
|_=>false end.
Lemma is_inc_eq x e:is_inc x e=true ->e=inc_by_one x.
Proof.
unfold is_inc;destruct e;try discriminate;
repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold inc_by_one;congruence.
Qed.
Fixpoint walk (x:varname)(p:prog 64)(i:bool):option bool:=
match p with
|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i
|Assign Local y e=>if bool_decide(x=y) then
if i then None else if is_inc x e then Some true else None
else Some i
|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end
|_=>None end.
Section Offset.
Variable offset:N.
Hypothesis small:offset=0 \/ offset=1 \/ offset=2 \/ offset=3 \/ offset=4.
Definition at_bit {F} x i (st0:state 64 F):=FLOOKUP (locals st0) x=Some(Val(Word(n2w (if i:bool then offset+1 else offset)))).
Lemma advance {F} x p (st0 t:state 64 F) i j:walk x p i=Some j ->
at_bit x i st0 ->evaluate(p,st0)=(None,t)->at_bit x j t.
Proof.
revert st0 t i j;induction p;intros st0 t i j W A E;cbn[walk]in W;try discriminate W;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(bool_decide(x=m))eqn:D;[discriminate|assert(x<>m)by(intro H;rewrite (proj2 (bool_decide_spec _) H) in D;discriminate)].
destruct(eval st0 e)as[v|];[destruct(bool_decide(s=shape_of v))|];try discriminate E.
destruct(evaluate(p,_))as[r u]eqn:R. injection E as B <-;subst r.
assert(C:at_bit x i(set_locals(locals st0|+(m,v))st0)).
{ unfold at_bit;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A]. }
specialize(IHp _ _ _ _ W C R).
unfold at_bit;cbn[set_locals locals];destruct(FLOOKUP(locals st0)m);cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact IHp.
- destruct v;try discriminate W.
destruct(bool_decide(x=m))eqn:D.
+ apply bool_decide_spec in D;subst m;destruct i;try discriminate W.
destruct(is_inc x e)eqn:L;[apply is_inc_eq in L;subst e|discriminate W].
injection W as <-. unfold at_bit in A. cbn[inc_by_one eval extra.OPT_MMAP]in E;rewrite A in E.
assert (Step:((if is_valid_value st0 Local x (Val(Word(n2w(offset+1)))) then (None,set_kvar Local x (Val(Word(n2w(offset+1)))) st0) else (Some (@panSem.Error 64),st0))=(None,t))) by (destruct small as [H0|[H0|[H0|[H0|H0]]]];rewrite H0 in E |- *;exact E).
clear E;rename Step into E.
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ assert(x<>m)by(intro H;rewrite (proj2 (bool_decide_spec _) H) in D;discriminate);injection W as <-.
destruct(eval st0 e);[destruct(is_valid_value _ _ _ _)|];try discriminate E.
injection E as <-;unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
- destruct(walk x p1 i)eqn:B;[|discriminate W].
destruct(evaluate(p1,st0))as[[r|]u]eqn:R;[discriminate E|].
exact(IHp2 _ _ _ _ W (IHp1 _ _ _ _ B A R) E).
Qed.


End Offset.
End Qc8F.

Module QbCo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import Qa42 Qbhb.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>statement_steps p end.
Fixpoint straight (p:prog 64):bool:=match p with
|panLang.Break=>false
|Seq x y|If _ x y=>straight x && straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call (Some(_,Some(_,(_,h)))) _ _=>straight h
|_=>true end.
Definition is_t (x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain (p:prog 64):bool:=match p with
|Assign _ _ _=>true|Seq x y=>plain x && plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base (p:prog 64):Z:=Z.of_N(bare p)+match p with
|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0 (base p-b) else 0.
Definition guard (x:varname):exp 64:=Cmp asm.Less (Var Local x)(panLang.Const(n2w 24)).
Definition hits (x:varname)(e g:exp 64):bool:=match e,g with
|panLang.Const w,Cmp asm.Less (Var Local y)(panLang.Const v)=>
bool_decide(x=y) && bool_decide(w=n2w 0) && bool_decide(v=n2w 24)
|_,_=>false end.
Import Qc8F.
Local Open Scope Z_scope.
Definition doubles (x:varname) q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b (x:varname)(e:exp 64)(p:prog 64):Z:=match p with
|Seq (While g q) _=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0) else 0
|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows (b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=
let own:=Z.of_N(bare p) in
match p with
|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min (if is_t x then 10000+fst(fst l) else fst(fst l)) (snd(fst l)+fst(fst r)),
own+snd(fst l)+snd(fst r),own+Z.min (snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in (h+fst(fst z),h+snd(fst z),h+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b) in
(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with
|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h)))) in (a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,10000)
|None=>(g,10000,d) end
|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in
(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,10000)
|panLang.Return _=>(own,10000,own)
|panLang.Raise _ _=>(own,10000,10000)
|_=>(own,own,10000) end.
Definition surplus b allow p:=let z:=flows b allow p in (fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0) end.
Fixpoint safe b allow (p:prog 64):bool:=match p with
|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x && safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q
|Call (Some(_,Some(_,(_,h)))) _ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow (fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p && ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).


Definition improve b (a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a (fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b (n:nat):funname->credits:=match n with O=>(fun f=>(Qbhb.guest_allow f,Qbhb.guest_allow f))|Datatypes.S i=>improve b (updated b i) end.
Definition a5:=updated 9 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.

Local Opaque a5.
Lemma checked_lookup (fs:list (funname*(list(varname*shape)*(prog 64*shape)))) b allow name args p rt :
List.forallb (ok b allow) fs=true ->
FLOOKUP (FUPDATE_LIST FEMPTY fs) name=Some(args,(p,rt)) ->
safe b allow p=true /\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct (ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as [A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list (funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb (ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt : FLOOKUP env name=Some(args,(p,rt)) ->
valid p=true /\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F) name (vs:list (v 64)) p ls rt :
code s=env -> lookup_code (code s) name vs=Some(p,(ls,rt)) ->
valid p=true /\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name) as [[args [q sh]]|] eqn:L;[|discriminate].
destruct (andb _ _);[|discriminate];intros [= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QbCo.

Module QbVd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered (x:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(args,(p,sh))):=x in (args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front (p:prog 64):N:=match p with
|Seq x y=>front x+N.of_nat(settle x)+front y
|If _ x y=>N.max(front x)(front y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q)))) _ _=>front q
|_=>0 end.
Fixpoint plain (p:prog 64):bool:=match p with
|Tick=>false
|Seq x y|If _ x y=>plain x && plain y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q)))) _ _=>plain q
|While _ q=>plain q && (front q<=?128)
|_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name (vs:list(v 64)) p ls sh:
lookup_code orig_table name vs=Some(p,(ls,sh)) ->
(plain p=true /\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite <-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn [altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros [= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds (s t:state 64 F) c:
evaluate_decls s ds=Some t ->
evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c (functions(List.map stamp ds))) t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as <-;reflexivity.
- destruct d;cbn [stamp List.map evaluate_decls functions] in E|-*;
try rewrite eval_set_code;try exact(IH s c E).
all:try change (set_locals FEMPTY(set_code c s)) with (set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn [structs eshapes globals set_code] in *;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E) end].
cbn [name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u (c |+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f)))) E) end.
Qed.
End Map.
End QbVd.

Module Qb1w.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QbVd.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted (s:state 64 F) k:=set_clock k(set_code shadow_table s).
Definition advances n p (s:state 64 F):=forall r t k pad,plain p=true -> code s=orig_table ->
evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->
exists l,400*clock t+pad<=l /\ evaluate(mark n p,painted s k)=(r,painted t l) /\
source_work bare (mark n p)(painted s k)=source_work statement_steps p s.
Lemma painted_eval (s:state 64 F) k:eval (painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=statement_steps p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst [[tag [v h]]|]]|];reflexivity.
- destruct o as[[dst [[tag [v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p (s:state 64 F) k:
N.of_nat n<=k ->
evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\
source_work bare (prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn (k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite source_work_unfold;cbn[work_layer];rewrite T,<-source_work_unfold,B.
change (prefix_grade 0(sum_grades(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qb1w.

Module QdNQ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QbVd Qb1w.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p (s:state 64 F) k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(delay p,painted s (k+1))=(a,painted m h) /\
source_work bare (delay p)(painted s (k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve [
match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s (k+1) ltac:(cbn;lia))as[A W] end;
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+ exact(evaluate_add_clock_eq _ _ _ _ 1 (conj E N)).
+ rewrite !source_work_unfold;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !source_work_unfold;cbn[work_layer];rewrite (painted_eval s k) in E;rewrite (painted_eval s (k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal (@fst _ _) E))].
destruct(negb _).
+ destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite <-!source_work_unfold,W;reflexivity]].
+ destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite <-!source_work_unfold,W;reflexivity]].
Qed.
Lemma late_run p (s:state 64 F) k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(later_tick p,painted s (k+1))=(a,painted m h) /\
source_work bare (later_tick p)(painted s (k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\
source_work bare (Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s (k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !source_work_unfold;cbn[work_layer].
rewrite (evaluate_eqn (If e (Return e0) Skip) (painted s k)) in E;cbn[evaluate_body]in E.
rewrite (evaluate_eqn (If e (Return e0) Skip) (painted s (k+1))),(evaluate_eqn (If e (Return e0) Skip) (painted s k));cbn[evaluate_body].
rewrite (painted_eval s k) in E;rewrite (painted_eval s (k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal (@fst _ _) E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+ injection E as <- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1 (conj R N));split;reflexivity.
+ rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite (evaluate_eqn Skip (painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq (k+1) 0)ltac:(lia));change ((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+ rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+ rewrite T;destruct(work_layer bare (source_work bare) p2 (painted s k));reflexivity.
Qed.
Lemma many_run n p (s:state 64 F) k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(late_many n p,painted s (k+N.of_nat n))=(a,painted m h) /\
source_work bare (late_many n p)(painted s (k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p (s:state 64 F) k a m j:
N.of_nat n<=k -> evaluate(p,painted s (k-N.of_nat n))=(a,painted m j) ->
a<>Some panSem.Error -> a<>Some panSem.TimeOut ->
exists h,j<=h /\ evaluate(sparse n p,painted s k)=(a,painted m h) /\
source_work bare (sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as [|n].
- change(N.of_nat O)with 0 in *;rewrite N.sub_0_r in *;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+ destruct(paid_prefix n (delay p) s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+ pose proof(many_run (Datatypes.S n) _ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End QdNQ.

Module Qc8G.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QdNQ QbVd Qb1w.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with |-context[if ?b then _ else _]=>destruct b;[lia|] end;lia. Qed.
Lemma while_run n e p (s:state 64 F):
(n<=5)%nat ->
advances n p (dec_clock s) ->
(forall m:state 64 F,clock m<clock s -> advances n (While e p) m) ->
advances n (While e p) s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn [plain] in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn [front] in L;pose proof(bare_same n (While e p) Orig)as H;cbn [mark] in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !source_work_unfold;cbn[work_layer];unfold enters_loop;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as <- _;contradiction].
destruct(negb _);[|injection E as <- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with |-context[if ?b then _ else _]=>destruct b end;lia).
rewrite <-!source_work_unfold.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m (k-1-N.of_nat(toll n p)) pad Plain C B ltac:(intros ->;injection E as <- _;contradiction)
ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&R&T).
destruct(sparse_run (toll n p)(mark n p)(dec_clock s)(k-1) a m j ltac:(lia) R ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[repeats_loop];try solve[injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia) r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark] in Y,U;
exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qc8G.

Module QdNR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QbVd Qb1w.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple (p:prog 64):Prop:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False
|_=>True end.
Lemma simple_run n p (s:state 64 F):simple p -> advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof (bare_same n p P) as H.
destruct p;try contradiction;try discriminate P;
cbn [mark] in H|-*;rewrite evaluate_eqn in E|-*;cbn [evaluate_body] in E|-*;
rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;
unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;
cbn [painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];
repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? end;
injection E as <- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock] in Mon|-*;lia|split;[reflexivity|rewrite !source_work_unfold;cbn [work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End QdNR.

Module QdNS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QbVd Qb1w.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q (s:state 64 F):
advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n (Seq p q) s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn [front] in L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !source_work_unfold;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k (pad+N.of_nat(settle p)+front q) U C A ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as <- <-;exists j;split;[lia|split;[reflexivity|now rewrite <-!source_work_unfold,D]].
- destruct(paid_prefix (settle p) (mark n q) m j ltac:(lia)) as [PE PW].
destruct(Q m eq_refl r t (j-N.of_nat(settle p)) pad V (eq_trans(evaluate_code_invariant _ _ _ _ A) C) E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite <-!source_work_unfold,PW,D,W]].
Qed.
Lemma if_run n e p q (s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn [front] in L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as <- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite <-!source_work_unfold,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite <-!source_work_unfold,W]].
Qed.
Lemma dec_run n x sh e p (s:state 64 F):
(forall v,advances n p(set_locals(locals s |+ (x,v))s)) -> advances n (Dec x sh e p) s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn [front] in L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as <- _;contradiction].
destruct(bool_decide _);[|injection E as <- _;contradiction].
set(z:=set_locals(locals s |+ (x,v))s) in *.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as <- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite <-!source_work_unfold,W]].
Qed.
End Marked.
End QdNS.

Module QdNT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QbVd Qb1w Qc8G.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p (m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn [front] in L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.

rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];unfold call_work;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as <- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound] Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s)) in *.
change(set_locals ls(dec_clock(painted s k)))with(painted z (k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with |-context[if ?b then _ else _]=>destruct b;[lia|] end;lia).
destruct(paid_prefix (levy f)(mark(reserve f)b) z (k-1) ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH (reserve f) b z (reserve_limit f) ltac:(lia) a m (k-1-N.of_nat(levy f)) (pad+front q) Pl C Body
ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as <- _;contradiction|injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as <- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m)) in *.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as <- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia) a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n (o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=
match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n (Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];unfold call_work;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as <- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound] Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s)) in *.
change(set_locals ls(dec_clock(painted s k)))with(painted z (k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with |-context[if ?b then _ else _]=>destruct b;[lia|] end;lia).
destruct(paid_prefix (levy f)(mark(reserve f)b) z (k-1) ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH (reserve f) b z (reserve_limit f) ltac:(lia) a m (k-1-N.of_nat(levy f)) (pad+front (Call kind f es)) Pl C Body
ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as <- _;contradiction|injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind] in *;try solve[injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with |-context[negb ?b]=>destruct(negb b);[injection E as <- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)
by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as <- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as <- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as <- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as <- _;contradiction].
all:destruct(andb _ _);[|injection E as <- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in *;
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia) r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End QdNT.

Module QdNU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbhb.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa42 QbCo QgH.
Local Open Scope fmap_scope.
Import QbVd Qb1w Qc8G QdNR QdNS QdNT.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p (s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p (s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;
try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B (Datatypes.S(N.to_nat(clock s))) n p s ltac:(lia)).
Qed.
End Marked.
End QdNU.

Module Qc8H.
 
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
Import QbVh QbVi QG Qhv Qak.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qbd4 Qa42.

Import panProps.
Lemma nonfailure (s:panSem.state 64 HostMemory) k r t out :
evaluate(entry_call,set_clock k s)=(r,t) -> source_outcome r out ->
semantics s (strlit "main") <> Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change (Call None (strlit "main") []) with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j (conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k (conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as <- _.
destruct a as[[]|];exact (False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames [] early=Some [].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace (MAP FST(functions early)) with (MAP FST(functions structured));[exact structured_names|].
vm_cast_no_check(eq_refl (MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qc8H.

Module Qc8I.
 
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
Import QbVh QbVi QG Qhv Qak.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qbd4 Qa42.

Import panProps.
Import Qc8H.
Theorem early_entry input s0 k r t :
evaluate_decls (set_structs [] (sourceInitialState input)) shadow=Some s0 ->
evaluate (entry_call,set_clock k s0)=(r,t) -> r<>Some panSem.Error ->
exists c0 ct, evaluate_decls (set_structs [] (sourceInitialState input)) early=Some c0 /\
evaluate (entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t /\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set (initial := set_structs [] (sourceInitialState input)) in *.
assert (start_rel : pan_simpProof.state_rel initial initial (code initial)).
{ split; [unfold initial; reflexivity|]. split; [auto|].
intros f ps p sh lookup. change (FLOOKUP FEMPTY f=Some (ps,(p,sh))) in lookup; discriminate lookup. }
destruct (pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D) as [c0 [decls rel]].
destruct rel as [R [_ translated]]. exists c0,(set_code (code c0) t). split; [exact decls|].
split; [|split; reflexivity].
replace (set_clock k c0) with (set_code (code c0) (set_clock k s0)) by (rewrite R at 2; destruct s0; reflexivity).
exact (pan_simpProof.compile_correct_aux entry_call (set_clock k s0) r t (code c0) E good translated).
Qed.


Definition shadow_run input out events cap:=exists s0 res t,
evaluate_decls (set_structs [] (sourceInitialState input)) shadow=Some s0 /\
evaluate(entry_call,set_clock cap s0)=(res,t) /\ source_outcome res out /\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
semantics_decls (sourceInitialState input) (strlit "main") early<>Fail ->
observe_decls k (sourceInitialState input) (strlit "main") early =
observe_decls (SUC k) (lowered_initial input mem ls) (strlit "main") later.
Proof.
intros memory_ok src. unfold later.
pose proof (source_globals_allocatable input) as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc; cbn [THE] in alloc. rewrite source_globals_size in alloc.
destruct alloc as (_ & disjoint & outside & fits).
apply (globals_clock_transfer k _ _ _ _ (bytes_in_word*n2w globalsWords)%w
(addresses (top_addr (sourceInitialState input)) globalsWords) mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute; reflexivity|]. split; [vm_compute; intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm; exact fits|]. split.
- rewrite early_identity; apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
shadow_run input out events cap ->
exists ctx s r t,
decs_stcnames [] later=Some ctx /\
evaluate_decls (set_structs ctx (lowered_initial input mem ls)) later=Some s /\
evaluate (entry_call,set_clock (SUC cap) s)=(r,t) /\ source_outcome r out /\ events=io_events (ffi t).
Proof.
intros M (s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert (priced : observe_decls cap (sourceInitialState input) (strlit "main") early = Some (r,events)).
{ unfold observe_decls; rewrite early_context,D. unfold observe_clock; change (TailCall (strlit "main") []) with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct (extract_clocked_run _ _ _ _ _ _ priced) as (ctx & s & u & C & A & R & same).
exists ctx,s,r,u; repeat split; try assumption; symmetry; exact same.
Qed.
End Qc8I.

Module QcKB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Import Qc8F QbCo.
Import QOZ.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p (s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] in E;try discriminate E;destruct (negb _) in E;[|discriminate E].
destruct (clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;exact(IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->
forall (st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IH _ A _ _ R)|exact (IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst [[tag [var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as [[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall (st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [safe];intros C st u E;try discriminate C;
try solve[exact(while_catches_continue _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IH _ A _ _ R)|exact (IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst [[tag [var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as [[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.

Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with
|Cmp _ (Var Local x) _=>if (bool_decide(e=guard x) && doubles x q) then
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0)))) then 3*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1)))) then 2*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2)))) then award 9 q else 0
else 0
|_=>0 end.
Lemma second_nonnegative {F} e q (st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with
|Seq x _=>bonus x st
|While e q=>match eval st e with Some (Val (Word w))=>if negb(bool_decide(w=n2w 0)) then award 9 q+second e q st else 0|_=>0 end
|_=>0 end.
Lemma positive {F} p (st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in *;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g: hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;
repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite !Bool.andb_true_iff;intros [[A B] C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p (st:state 64 F) v:eval st e=Some v ->
credit 9 x e p<=bonus p (set_locals (locals st |+ (x,v)) st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as <-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change (award 9 p1 + (if doubles x p1 then 3*award 9 p1 else 0) <= award 9 p1 + second (guard x) p1 (set_locals (locals st |+ (x,Val(Word(n2w 0)))) st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with |-context[bool_decide ?d]=>rewrite (proj2 (bool_decide_spec d) eq_refl) end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 9 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 9 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p (st u:state 64 F) r:plain p=true ->
evaluate(p,st)=(r,u) ->r=None \/ r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as <- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as <- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as <- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as <- _;eapply IHp1|eapply IHp2];eassumption.
Qed.

Lemma second_paid {F} e p (st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->
second e p st<=bonus (While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_ && _)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto) _ _ (dec_clock st) t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change (3*award 9 p<=award 9 p+second (guard m) p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite (proj2 (bool_decide_spec d) eq_refl) end.
assert (0<=award 9 p) by (unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d) end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto) _ _ (dec_clock st) t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change (2*award 9 p<=award 9 p+second (guard m) p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite (proj2 (bool_decide_spec d) eq_refl) end.
assert (0<=award 9 p) by (unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d) end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto) _ _ (dec_clock st) t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change (award 9 p<=award 9 p+second (guard m) p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite (proj2 (bool_decide_spec d) eq_refl) end.
assert (0<=award 9 p) by (unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d) end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p (st:state 64 F):award 9 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End QcKB.

Module Qcik.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Import QbCo.
Import QOZ.
Local Opaque evaluate.
Import QcKB.
Section Simulation.
Variable defs:list (funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb (ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid (p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->
let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in
(fst(fst(flows 9 a5 p))<=balance)%Z /\
(fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run (f:@subrun F) p := forall st k,valid p=true -> code st=env defs ->
f p st=Some k -> paid p st k (evaluate(p,st)).
Lemma tick_exit p (st u:state 64 F) r:
is_t p=true -> evaluate(p,st)=(Some r,u) -> r=panSem.TimeOut \/ r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=
repeat multimatch goal with H:paid ?p ?s _ _ |- _ =>
match goal with _: (0<=bonus p s)%Z |- _=>fail 1|_=>pose proof(positive p s)end end;
unfold paid in *;cbn [bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar] in *;
let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut -> _ |- _ =>specialize(H ltac:(congruence) ltac:(congruence)) end;
repeat match goal with H:_ /\ _|-_=>destruct H end;
try match goal with |-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q) eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in * end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);
repeat match goal with H:forall v,?r=Some(panSem.Return v) -> _ |- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H] end;
repeat match goal with H:?r=None -> _ |- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H] end;try match goal with |-context[if straight ?q then _ else _]=>destruct (straight q) end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run (work_layer charge lower) p.
Proof.
intros low p;induction p;intros st k V M W;
lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q) as AB end.
all:try discriminate V.
all:try solve [lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof (source_cost_sound q 0 eq_refl st) end;
cbn [work_layer] in W;injection W as <-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn [safe] in V;try apply Bool.andb_true_iff in V as [V1 V2].
all:rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate;
cbn [work_layer] in W.
- destruct (eval st e) as [v|]eqn:Ex; [destruct (bool_decide _)|]; try (try injection W as <-; cash).
destruct (work_layer charge lower p _) as [n|] eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof (IHp (set_locals (locals st |+ (m,v)) st) _ V M A) as C. destruct (evaluate (p,_)); injection W as <-.
cash.
- destruct (work_layer charge lower p1 st) as [n|] eqn:A;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E; try discriminate W;
pose proof (IHp1 _ _ V1 M A) as C; rewrite E in C; cbn [snd] in *.
+ injection W as <-; cash.
+ destruct (work_layer charge lower p2 t) as [more|] eqn:B; [|discriminate].
pose proof (IHp2 _ _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cash.
- destruct (eval st e) as [[[w]|vals|name vals]|]; try (try injection W as <-; cash).
destruct (negb _); match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer charge lower q t) eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof (IH _ _ ltac:(assumption) M A) end end;
injection W as <-; cash.
- apply Z.leb_le in V1. unfold enters_loop in W;unfold paid;cbn[bonus]. destruct (eval st e) as [[[w]|vals|name vals]|]; try (try injection W as <-; cash).
destruct (negb (bool_decide _)); [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
cbn [negb andb] in W. rewrite ?fix_clock_evaluate.
destruct (work_layer charge lower p (dec_clock st)) as [n|] eqn:A;
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E; try discriminate W.
pose proof (IHp (dec_clock st) _ V2 M A) as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 9 p=0%Z \/ (r=None /\ (award 9 p<=snd(fst(flows 9 a5 p))-9)%Z) \/ r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite (plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)9);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br (dec_clock st) t)as NB|].
all:destruct r as [[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E]; cbn [repeats_loop] in W;
try solve[injection W as <-;assert(award 9 p=0%Z)by (intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];
try solve [injection W as <-; cash].
all: destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all: first [pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all: destruct (lower (While e p) t) as [more|] eqn:B; [|discriminate W];
pose proof (low (While e p) t _ Whole (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cash.
- rename V into V2. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; destruct o as [[dest [[tag [var h]]|]]|];cash].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; destruct o as [[dest [[tag [var h]]|]]|];cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;destruct o as [[dest [[tag [var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee defs OK _ _ _ _ _ _ M L) as [valid credit]. unfold surplus in credit.
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. subst entry.
destruct r as [[]|]; destruct o as [[dest [[tag [var h]]|]]|]; cbn beta iota in W,V2;
try solve [injection W as <-; cash].
all: repeat match goal with
| |- context [if ?test then _ else _] => destruct test
| dest : option (varkind * _) |- _ => destruct dest as [[? ?]|]
| |- context [FLOOKUP ?m ?v] => destruct (FLOOKUP m v)
end; try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
try solve [injection W as <-; cash].
all: match goal with |- context [evaluate (?h,?u)] =>
destruct (lower h u) as [more|] eqn:B; [|discriminate W];
pose proof (low h u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D end;
injection W as <-; cash.
- rename V into V2. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cash].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee defs OK _ _ _ _ _ _ M L) as [valid credit]. unfold surplus in credit.
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. subst entry.
destruct r as [[]|]; cbn beta iota in W;
try solve [injection W as <-; cash].
destruct (andb _ _); [|injection W as <-; cash].
match type of W with context [lower ?q ?u] =>
destruct (lower q u) as [more|] eqn:B; [|discriminate W];
pose proof (low q u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D; destruct (evaluate (q,u)) end.
injection W as <-; cash.
- injection W as <-;destruct(clock st =? 0);cash.
Qed.
Theorem priced_work_clock p (s:state 64 F) k :
valid p=true -> code s=env defs -> source_work charge p s=Some k ->
paid p s k (evaluate(p,s)).
Proof.
assert (H:forall d p,priced_run (work_at charge d) p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qcik.

Module QdNV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qa8W QN QaF Qje QbA QaN.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbCo Qa42.
Lemma allowance_ok: List.forallb (ok 9 a5)(functions shadow)=true /\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb (ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End QdNV.

Module Qct4.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb86 QciH QNB QaN QaF QG Qak QN QUm QciI Qpc.
Open Scope N_scope.
Import ZArith.
Import QbtA Qx3 Qvt QcY9 Qbhb QcZa.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QbNw Qa42 QbVd Qb1w QdNU Qc8I.
Import QbCo Qcik QdNV.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn [flows fst snd];rewrite (proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks (n:N):=(n+15)/9.
Lemma dominates p:bare p<=statement_steps p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:
input_work_budget input out budget -> input_clock_budget input out (budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(source_work_total statement_steps entry_call (set_clock k s0)) as [n W].
pose proof(bounded _ _ _ _ _ _ D I E O W) as Price.
rewrite guest_ast_structs_empty in D;injection D as <-.
rewrite <-source_declarations_evaluation in I.
assert(M:panSem.code (set_clock k s0)=orig_table) by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qcik.priced_work_clock _ unmarked_ok statement_steps dominates entry_call (set_clock k s0) n eq_refl M W) as Paid.
rewrite E in Paid;unfold Qcik.paid in Paid;destruct (Paid ltac:(cbn[fst];intros ->;exact O) ltac:(cbn[fst];intros ->;exact O)) as [P _];rewrite marked_floor in P.
cbn [QcKB.bonus entry_call snd clock set_clock] in P;unfold budget_ticks;lia.
Qed.
Theorem shadow_paid input out events budget:
sourceBehaviour input=Terminate out events ->
input_work_budget input out budget -> shadow_run input out events (budget_ticks budget).
Proof.
intros src bounded;destruct(finite_source_run _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(source_work_total statement_steps entry_call (panSem.set_clock k s))as[n W].
pose proof(bounded _ _ _ _ _ _ S D E O W)as Price.
rewrite guest_ast_structs_empty in S;injection S as <-.
rewrite <-source_declarations_evaluation in D.
assert(M:panSem.code(panSem.set_clock k s)=orig_table)by exact(evaluate_decls_functions _ _ s D).
assert(ok:r<>Some panSem.TimeOut)by(intros ->;exact O).
destruct(marked_runs 0%nat entry_call (panSem.set_clock k s) ltac:(lia) r t (400*k) 0 eq_refl M E ltac:(intros ->;exact O) ok ltac:(change(400*k+0+0<=400*k);lia))as(l&_&R&G).
rewrite W in G.
set(u:=panSem.set_code shadow_table s).
change (panSem.evaluate(entry_call,panSem.set_clock (400*k) u)=(r,painted t l))in R.
change (source_work bare entry_call(panSem.set_clock (400*k) u)=Some n)in G.
pose proof(Qcik.priced_work_clock _ (proj1 allowance_ok) bare (fun _=>N.le_refl _) entry_call (panSem.set_clock (400*k) u) n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold Qcik.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[QcKB.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock] in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock (400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _ (b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t (b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End Qct4.

Module QdNW.
 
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

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import QbVh QbVi QG Qhv Qak.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qbd4.
Import QaGO QbtA.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qa42 Qc8H Qc8I Qc8D.
Lemma down_ok:Qa42.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl Qa42.down). Qed.
Lemma local_limit:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qa42.down early.
Theorem local_crep_run input mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
shadow_run input out events cap ->
exists res u, crepSem.evaluate (crepLang.Call None (strlit "main") [],
crepSem.set_clock (SUC cap) (local_initial input mem))=(res,u) /\
crep_outcome res out /\ events=io_events (crepSem.ffi u).
Proof.
intros M price. destruct (local_globals_run input mem FEMPTY out events cap M price)
as (ctx & st & r & final & C & D & E & O & obs).
destruct (crep_decls_at (SUC cap) (lowered_initial input mem FEMPTY)
(local_initial input mem) later (strlit "main") ctx st r final out)
as (res & u & run & out_ok & clocks & fs).
- unfold state_rel; repeat split; reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold local_initial;cbn [code set_code];rewrite down_ok;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact local_limit.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u; split; [exact run|]. split; [exact out_ok|now rewrite <-fs].
Qed.
End QdNW.

Module QbCp.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ QJ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv QbW.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QVF QXj QdV QY.
Import Qwr Qabp QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Local Opaque root_lookup.

Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Local Opaque root_lookup.

Import alignment.
Import Qa3F Qhx.
Definition blocks {F} (s:state 64 F):=(lift(heap_credit(globals s))+7)/8.
Lemma blocks_le {F} (s t:state 64 F):below_heap s t->blocks t<=blocks s.
Proof. intro L;unfold blocks;apply N.div_le_mono;[lia|];apply N.add_le_mono_r,lift_mono,L. Qed.
Lemma alloc_blocks {F} n pc ls rt (s t:state 64 F) v:code s=guest_table ->lookup_code guest_table (strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros C L E Pos;pose proof(alloc_room _ _ _ _ _ _ _ C L E)as Lt.
unfold room in Lt.
unfold lookup_code in L;rewrite alloc_lookup_fields in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(heap_alloc_return _ _ n v) in E;[|exact C|reflexivity];destruct E as (p & Old & Room & Cap & _ & _ & Writes).
assert(A:=aligned_heap_next p n);apply aligned_w2n in A;change(w2n(heap_next p n) mod 8=0)in A.
assert(B:lift(heap_credit(globals t)) mod 8=0).
{ unfold lift,heap_credit;rewrite Writes,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn [ValWord].
destruct(N.leb_spec (w2n(heap_next p n))(w2n heap_limit));[|lia].
destruct(N.ltb_spec(w2n heap_limit)(w2n heap_limit-w2n(heap_next p n)));[lia|].
pose proof(N.div_mod (w2n(heap_next p n)) 8 ltac:(lia)).
change(w2n heap_limit)with 2952790016 in *.
apply N.mod_divide;[lia|exists (369098752-w2n(heap_next p n)/8);lia]. }
unfold blocks;set(a:=lift(heap_credit(globals t)))in *;set(b:=lift(heap_credit(globals s)))in *.
pose proof(N.div_mod a 8 ltac:(lia));pose proof(N.div_mod (a+7) 8 ltac:(lia));pose proof(N.div_mod (b+7) 8 ltac:(lia)).
pose proof(N.mod_lt (b+7) 8 ltac:(lia));lia.
Qed.
Lemma bound_blocks {F} key sh e q (s t:state 64 F) v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh (strlit "alloc") [e] q,s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros Chk M Ev E Pos;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & (vs & Args & L & Ck) & B & Q & G).
cbn [extra.OPT_MMAP] in Args;rewrite Ev in Args;injection Args as <-;rewrite(proj1 M)in L.
pose proof(alloc_blocks _ _ _ _(dec_clock s)z rv(proj1 M)L B Pos)as Drop;change(blocks(dec_clock s))with(blocks s)in Drop.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk (Mz:mapped(set_var key rv(set_locals(locals s)z))) Q I)as Le;unfold below_heap in Le;cbn [set_var set_locals globals] in Le.
refine (N.le_lt_trans _ _ _ _ Drop);apply blocks_le;unfold below_heap;rewrite G;exact Le.
Qed.
End QbCp.

Module QbPv.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
 
Import QPN Qa3F QbCp.
Definition ridge:=While (fst trie_row_parts) trie_row.
Definition ridge_mark(p:prog 64):=match p with While _ (DecCall _ _ f _ _)=>bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Theorem ridge_arenas {F}(start u:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start ridge u ->guest_arenas u.
Proof.
intros M B U P Time Site.
refine(paired_source_arena ridge_mark start u ridge lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbPv.

Module QdNX.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ QJ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv QbW.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QVF QXj QdV QY.
Import Qwr Qabp QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Local Opaque root_lookup.

Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Local Opaque root_lookup.

Import alignment.
Import Qa3F Qhx.
Import QbCp.
Lemma nibble_blocks {F} (len:N)(s t:state 64 F) v:mapped s ->has_word s(strlit "klen")(n2w len) ->1<=len<=9 ->evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
blocks t<blocks s.
Proof.
intros M K Len E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn [function_body guestFn_mpt_nibble_key body] in A.
rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|] end;try(injection A as <- <-;discriminate E).
destruct(bool_decide _);cbn [negb] in A.
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;injection A as <- <-.
unfold key_long in E;cbn [function_body guestFn_mpt_nibble_key body] in E.
refine(bound_blocks _ _ _ _ s t v (n2w(2*len)) _ M _ E _);[vm_compute;reflexivity| |rewrite w2n_n2w,N.mod_small;[lia|change (dimword 64)with 18446744073709551616;lia]].
cbn [eval extra.OPT_MMAP];unfold has_word in K;rewrite K;rewrite <-word_mul_n2w;reflexivity.
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(mapped_preserved _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+ injection A as <- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn [evaluate_body] in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+ pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
* injection E as -> <-.
assert(Lt:blocks u<blocks u1).
{ refine(bound_blocks _ _ _ _ u1 u v (n2w 64) _ M1 _ A _);vm_compute;reflexivity. }
exact(N.lt_le_trans _ _ _ Lt (blocks_le s u1 Le)).
* exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st & y & Q).
destruct(sequence_normal _ _ _ _ Q)as(z & _ & R).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Lemma indexed_set_blocks {F}(s:state 64 F) a b e c d (len:N):mapped s ->eval s e=Some(ValWord(n2w len))->1<=len<=9 ->
forall body ls rt v z,QJ.entry_call s (strlit "mpt_set")[a;b;e;c;d] body ls rt ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->blocks z<blocks s.
Proof.
intros M Arg Len body ls rt v z (vs & Args & L & Ck) B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as <- <- <-|discriminate L].
cbn [extra.OPT_MMAP] in Args;rewrite Arg in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as <-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w len)))by reflexivity.
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2 & l2 & rt2 & rv & u & y & (vs2 & Args2 & L2 & Ck2) & B2 & Q & G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as <- <- <-|discriminate L2].
cbn [extra.OPT_MMAP] in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as <-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:blocks u<blocks e2)by(refine(nibble_blocks len e2 u rv Me _ Len B2);reflexivity);change(blocks e2)with(blocks s)in Lt end.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn [set_var set_locals globals] in Le;refine(N.le_lt_trans _ _ _ _ Lt);apply blocks_le;unfold below_heap;rewrite G;exact Le.
Qed.
End QdNX.

Module QdNY.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ QJ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv QbW.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QVF QXj QdV QY.
Import Qwr Qabp QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Local Opaque root_lookup.

Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Local Opaque root_lookup.

Import alignment.
Import Qa3F Qhx.

Import QtR QD9 QacI.
Lemma key_length {F}(s t:state 64 F) vs pc ls sh v:
mapped s->lookup_code guest_table(strlit "rlp_encode_word")vs=Some(pc,(ls,sh))->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t)->
exists n:N,v=ValWord(n2w n) /\ 1<=n<=9.
Proof.
intros M L E;unfold lookup_code in L;destruct(FLOOKUP guest_table _)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as [_ Sh];apply bool_decide_spec in Sh.
set(x:=set_locals _(dec_clock s))in E.
assert(W:world_is x {|wm:=memory x;wg:=fun a=>FLOOKUP(globals x)a|})by(split;auto).
destruct(source_work_total statement_steps b x)as[k K].
assert(A:List.map snd ps=List.map (shape_of (a:=64)) vs).
{ clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]]. }
destruct(encode_word_spec F ps b ret D x _ vs (fun _=>True) (fun u _ _=>word_in 1 9 u)
M W eq_refl A (conj (fun _ _=>I)(fun _ _ _ _ P=>proj2 P)) _ _ _ E ltac:(discriminate) K)as[w [_ V]].
destruct v as[[a]| |];try contradiction;exists(w2n a);rewrite n2w_w2n;split;[reflexivity|exact V].
Qed.
End QdNY.

Module Qc8J.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ QJ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv QbW.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QVF QXj QdV QY.
Import Qwr Qabp QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Local Opaque root_lookup.

Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Local Opaque root_lookup.

Import alignment.
Import Qa3F Qhx.
Import QbCp.
Import QdNX QdNY QPN QaB QaZ.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,QJ.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as <-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.

Lemma indexed_blocks {F}(s t:state 64 F):mapped s->evaluate(trie_row,s)=(None,t)->blocks t<blocks s.
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ s t E) as (vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(v & Call & Last).
rewrite(proj1 M)in Look.
destruct(key_length s z vs p ls sh val M Look Run)as[n [-> Len]].
assert(B:blocks z<=blocks s).
{ apply blocks_le;unfold below_heap.
unfold lookup_code in Look.
assert(D:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(function_body guestFn_rlp_encode_word,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look as <- <- <-|discriminate Look].
match type of Run with evaluate(_,?st)=_=>refine(body_fits (heap_credit(globals s)) _ st z _ _ _ _ M (N.le_refl _) Run) end;vm_compute;reflexivity. }
set(mid:=set_var (strlit "klen") (ValWord(n2w n)) (set_locals (locals s) z)) in *.
assert(Map:mapped mid) by exact(mapped_preserved _ _ _ _ Run M).
destruct(call_none _ _ mid v Call)as(pc&ls1&rt&rv&out&Enter&Back&->).
assert(K:eval mid (Var Local(strlit "klen"))=Some(ValWord(n2w n))).
{ unfold mid;cbn [eval set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "klen"=strlit "klen"));congruence. }
pose proof(indexed_set_blocks mid _ _ _ _ _ n Map K Len _ _ _ _ _ Enter Back)as Drop.
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
repeat match type of Last with context[match ?x with _=>_ end]=>destruct x eqn:?|context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate Last;injection Last as <-.
exact(N.lt_le_trans _ _ _ Drop B).
Qed.
End Qc8J.

Module Qct5.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QPN Qa3F QbCp QbPv Qc8J QeU QcE Qaa QJ Qae.
Theorem ridge_budget {F} root (start:state 64 F) b:(forall s,reached root start ridge s->blocks s<=31457280)->reached_budget root start trie_row b ->
let g:=fst trie_row_parts in let c:=statement_steps (While g trie_row) in
reached_budget root start (While g trie_row) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert (Bound:h<=c+(c+b)*rank s).
{ eapply (ranked_fine_work statement_steps g trie_row (fun st k=>mapped st /\ reached root start (While g trie_row) st /\ k=rank st) b);
[|exact(conj M (conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u [Map [At ->]] G nz clk B nt.
assert(Row:reached root start trie_row (dec_clock st)) by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price (dec_clock st) res u j Row Map B nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
- exfalso;exact(no_continue_checked trie_row eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with (w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(indexed_blocks (dec_clock st) u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma blocks_cap {F}(s:state 64 F):guest_arenas s -> blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,heap_credit;rewrite Ph;cbn [ValWord].
rewrite(proj2(N.leb_le (w2n h)(w2n heap_limit)) High).
destruct(N.ltb_spec(w2n heap_limit)(w2n heap_limit-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n heap_limit)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End Qct5.

Module QcKC.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ QJ.
Import QH7 QPN Qxh.
Import QKz Qb9t QwX.
Import Q3Q Qct5 QbPv QbCp.
Definition ridge_extra row (g:exp 64)(body:prog 64):=Some((statement_steps(While g body)+row)*31457281).
Definition ridge_work (update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using (ridge_extra(340+update))(sized_trie_prices update digest)(function_body guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold function_body;cbn [guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn [ridge_extra prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;
unfold ridge_work;lia.
Qed.

Lemma ridge_loop {F} root (start:state 64 F) b:
(forall s,reached root start ridge s->blocks s<=31457280)->reached_budget root start trie_row b ->
reached_loops root start (ridge_extra b)(function_body guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold function_body;cbn [guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque trie_row sized_trie_prices ridge_extra trie_trip_limit guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root (start:state 64 F) update digest:
(forall s,reached root start ridge s->blocks s<=31457280)->
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_budget root start (function_body guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(sized_trie_prices_valid _ _ _ _ U R) as Env.
apply(reached_quote_with_loops root start (ridge_extra(340+update))(sized_trie_prices update digest) Env);
[apply ridge_loop;[exact Lim|];exact(reached_quote_sound root start _ _ Env trie_row _ (default_loops _) (sized_trie_row_reflects update digest))|exact(ridge_reflects update digest)].
Qed.
End QcKC.

Module Qcil.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V QajB Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Import Qav QeP Qdg Qt4 QbCp Qct5 QcKC QbPv.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP guest_table(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[] end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite <-trie_price_checked;
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ sharp_set sharp_root))).
intros input ctxt s0 k ((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(Un & P).
intros st At;exact(blocks_cap _ (ridge_arenas _ _ 0 M B Un P (N.le_0_l _) At)). Qed.

Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(function_body guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition header_layers:=(strlit "compute_requests_hash",Qb1t.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match counted_quote(over header_layers)2(function_body guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:counted_quote(over header_layers)2(function_body guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some(trie_params,(function_body guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(covered_quote _ _ _ _ payload_checked).
refine(covered_put _ _ _ _ _ _ _ QaUj.requests_decl (covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(Qb1t.requests_hash_work _). }
refine(covered_put _ _ _ _ _ _ _ requests_known(covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(cell_body_sound _ _ _ _(walk_table_sound _)requests_checked). }
refine(covered_put _ _ _ _ _ _ _ withdrawal_decl(covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(withdrawal_budget _). }
exact(covered_put _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End Qcil.

Module QdNZ.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QfM QbGN QbGO Qad Qae Qao QaB QaM.
Import QcM Q5r QaI QaZ.
Lemma row_heap {F}(s t:state 64 F) hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(withdrawal_row,s)=(None,t) ->
exists top,heap_ptr_at t top /\ w2n hp+64<=w2n top /\ w2n top<=w2n heap_limit.
Proof.
intros M H Cap E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(function_body guestFn_encode_withdrawal_rlp,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_ =>
destruct(returning_withdrawal_encoding en z hp val M H Cap Call) as(size & B & -> & Room & Limit & G & W) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
destruct(seq_done _ _ _ _ Body) as(x & A & Rest).
destruct(seq_done _ _ _ _ Rest) as(y & B' & Adv).
destruct(store_keeps_bindings _ _ _ _ A) as(_ & Gx).
destruct(store_keeps_bindings _ _ _ _ B') as(_ & Gy).
exists (heap_next hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn [evaluate_body] in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as <-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdNZ.

Module Qc8K.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QfM QbGN QbGO Qad Qae Qao QaB QaM.
Import QcM Q5r QaI QaZ.
Import QdNZ QaHl QcE QaN QaF QdD Qbmq.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp") then Some Qbmq.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match normal_quote wd_env withdrawal_row with Some n=>n|None=>0 end.
Lemma row_budget F:@fine_budget F statement_steps withdrawal_row row_fee.
Proof.
refine(normal_quote_sound wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _) eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros [= <-];rewrite withdrawal_decl in D;injection D as _ <- _;exact(withdrawal_budget F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(statement_steps withdrawals_loop+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F) hp r k:
mapped s ->heap_ptr_at s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->
evaluate(withdrawals_loop,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps withdrawals_loop s=Some k ->k<=statement_steps withdrawals_loop+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun (p:state 64 F) n=>mapped p /\ exists h,heap_ptr_at p h /\ w2n h<=2952790016 /\ n=rank h).
eapply N.le_trans.
- refine(ranked_fine_work statement_steps (payload_count_guard "nwd") withdrawal_row inv row_fee _ (rank hp) s r t (conj M (ex_intro _ hp (conj H (conj Cap eq_refl)))) E Nt k W).
intros p n v out mid (Map & h & Ph & Lim & ->) Guard Nz Cl Body GoodBody;split.
+ exact(fun j=>row_budget F (dec_clock p) out mid j Map Body GoodBody).
+ pose proof(byte_flow_sound withdrawal_row eq_refl _ _ _ Body) as Exit.
destruct out as [o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(row_heap (dec_clock p) mid h Map Ph Lim Body) as(top & Pt & More & Cap').
exists(rank top);split.
* change(w2n top<=2952790016) in Cap';unfold rank;lia.
* exact(conj (mapped_preserved _ _ _ _ Body Map) (ex_intro _ top (conj Pt (conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End Qc8K.

Module Qc8L.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QaHl QfM.
Definition wd_mark(p:prog 64):=match p with While _ (DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem wd_arenas {F}(start u:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start withdrawals_loop u ->guest_arenas u.
Proof.
intros M B U P Time Site.
refine(paired_source_arena wd_mark start u withdrawals_loop lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qc8L.

Module QdN0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V QajB Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Import Qav QeP Qdg Qt4 QbCp Qct5 QcKC QbPv.
Import Qcil Qc8K Qc8L QaHl.
Definition wd_quote (_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using wd_quote (over header_layers) (function_body guestFn_payload_header) with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using wd_quote (over header_layers) (function_body guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_env:covered_env header_layers.
Proof.
refine(covered_put _ _ _ _ _ _ _ QaUj.requests_decl (covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(Qb1t.requests_hash_work _). }
refine(covered_put _ _ _ _ _ _ _ requests_known(covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(cell_body_sound _ _ _ _(walk_table_sound _)requests_checked). }
refine(covered_put _ _ _ _ _ _ _ withdrawal_decl(covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(withdrawal_budget _). }
exact(covered_put _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.



Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts) payload_env)).
intros input ctxt s0 k ((D&Facts)&Env).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(Un & P).
refine(reached_quote_with_loops _ _ _ _ Env _ _ _ payload_checked).
unfold function_body;cbn [guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as <-.
intros st r t j At Map E Nt W.
destruct(wd_arenas _ st 0 M B Un P (N.le_0_l _) At)as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.


Print payload_price.
End QdN0.

Module Qcim.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QajV Qxa Qaog Q19 Q8V QajB Qacq Q1q QJ Qaa.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QakH Qamd Qaht Qapc.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL Qaoh QKe.
Import QapF.
Import QanY QUS QRA Q91 QLO Qbf QdD Qg3.
Import QaqI.

Import Q61 Q4n QabU.
Import QtR QauK QW9 Qvr.


Import QeN.

Import words.

Import QawK.
Import Qat0 QbKy Q4m QaRb QaLQ QaM9.
Import Qb07 QbU1.
 
Import QbU2 QbfS QamE Qaoe QbB5 Qctv.
Import QjY QRZ QaL QaLP Qbu Qbpl.
Import Q19 Qb1t Qarw QLO QW9 Qb08.
Definition request_map:=sharp_table |+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=function_body guestFn_compute_requests_hash.
Definition req_cost:=Qb08.all_price trial_text (request_map,[]) 100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@normal_env F (normal_lookup request_map).
Proof.
apply put_name;[exact(sharp_table_sound F)|].
intros ps p sh D;cbn [fst snd] in D|-*;rewrite Qb1t.sha_decl in D;injection D as _ <- _;exact(sha_work F).
Qed.
Theorem five_cost {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn [fst snd] in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite <-Q.
exact(proj1(cost_sound _ _ _ _ s _ o (known_ok F request_map [] (request_map_sound F) (List.Forall_nil _))
(Qb08.all_loops_ok F trial_text 100 request_map [] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _)) M K H r t k E Nt W)).
Qed.
End Qcim.

Module Qcin.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.

Import QvS QavN QbdE QaqF Qati.


Import QPf QJO Qbq Qbc Qax.

Import QbdF QlG.
Import QfJ Qbm4 Qcim QbV2.
Definition hash_entry (p:prog 64):=match p with
|DecCall _ _ f _ (DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") && bool_decide(k=strlit "cat")
|_=>false end.
Definition outside_hash f:=header_trie_leaf f && negb(bool_decide(f=strlit "compute_requests_hash" \/ f=strlit "execute_block")).
Definition req_owner (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")
|_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(excluded_entry hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition req_site:prog 64:=Eval vm_compute in
match enclosing_on_spine req_owner hash_entry outside_hash (function_body guestFn_payload_header) with
|Some q=>q|None=>Skip end.
Lemma req_enclosed:
enclosing_on_spine req_owner hash_entry outside_hash (function_body guestFn_payload_header)=Some req_site.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match req_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma req_shape:req_site=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End Qcin.

Module QdN1.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.

Import QvS QavN QbdE QaqF Qati.


Import QPf QJO Qbq Qbc Qax.

Import QbdF QlG.
Import QfJ Qbm4 Qcim QbV2.
Import Qcin QLO QbQs.
Definition hash_rest:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma no_inner_hash {F}(s en:state 64 F):
code s=guest_table ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(child_code _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run (DecCall(strlit "mark")One(strlit "heap_mark")[] hash_rest) s q u)in Edge.
inversion Edge;subst.
- eapply(excluded_body _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(excluded_reach _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq (Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma hash_origin {F}(s en:state 64 F):
code s=guest_table ->reached after_request_encoding s req_body en ->
exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt /\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(reach_first _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(child_code _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as (vs & A & L & _) end.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply no_inner_hash;assumption].
- pose proof(excluded_reach _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity) Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End QdN1.

Module QdN2.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.

Import QvS QavN QbdE QaqF Qati.


Import QPf QJO Qbq Qbc Qax.

Import QbdF QlG.
Import QfJ Qbm4 Qcim QbV2.
Import Qcin QLO QbQs.
Lemma hash_arg {F}(s:state 64 F) hp n ls rt:
code s=guest_table ->n<=5 ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct [ValWord hp;ValWord(n2w n)]) ->
QJ.entry_call s(strlit "compute_requests_hash") header_request_args req_body ls rt ->
knows(set_locals ls(dec_clock s)) five.
Proof.
intros C Bound Req (vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn [OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
intros x a u;cbn [five rassoc];destruct(QtR.name_eqb_spec x (strlit "n"))as [->|D];[|discriminate].
intros [= <-] L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as <-.
change (0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End QdN2.

Module Qc8M.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QaHl QfM.
Import Qcin.
Theorem req_arenas {F}(start u:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start req_site u ->guest_arenas u.
Proof.
intros M B U P Time Site.
refine(paired_source_arena req_owner start u req_site lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qc8M.

Module QdN3.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.

Import QvS QavN QbdE QaqF Qati.


Import QPf QJO Qbq Qbc Qax.

Import QbdF QlG.
Import QfJ Qbm4 Qcim QbV2.
Import Qcin QLO QbQs.
Import QdN1 QdN2 Qc8M Qab.
Lemma site_count {F}(s en:state 64 F) hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached req_site s req_body en -> knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite req_shape in At.
destruct(reach_first _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(excluded_body _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(excluded_reach _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as (vs & A & L & _) end.
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _ =>
destruct(framed_request_array st t hp v M H Cap E)as(n & top & Bound & -> & _) end.
destruct(hash_origin _ _ Cu Rest)as(ls' & rt' & Call & ->).
eapply hash_arg;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdN3.

Module QcKD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V QajB Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Import Qav QeP Qdg Qt4 QbCp Qct5 QcKC QbPv.
Import Qcil Qc8K Qc8L QaHl.
Import QdN0 Qcim Qcin QdN3 Qc8M Qab QPf QlG Qaa.
Definition hash_prices f:=if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over header_layers f.
Definition payload_price:=Eval vm_compute in match normal_quote_using wd_quote hash_prices (function_body guestFn_payload_header) with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using wd_quote hash_prices (function_body guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts) payload_env)).
intros input ctxt s0 k ((D&Facts)&Env).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(Un & P).
set(body0:=function_body guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:reached_env body0 start hash_prices).
{ intros f ps p sh n Decl;unfold hash_prices;destruct(bool_decide _)eqn:Test.
- apply bool_decide_spec in Test;subst f;intros [= <-].
rewrite QaUj.requests_decl in Decl;injection Decl as _ <- _.
intros en r t j Path Me.
destruct(enclosing_on_spine_sound _ _ _ no_hash _ _ req_enclosed start en _ (proj1 Mh) Path hash_marked)as(v & V & Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(reached_trans _ _ _ _ _ _ AtH Rv)as Full.
destruct(req_arenas _ v 0 M B Un P (N.le_0_l _) Full)as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(five_cost en Me(site_count v en hp (path_mapped _ _ _ _ M Full) H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j (reached_trans _ _ _ _ _ _ AtH At)). }
refine(reached_quote_with_loops _ _ _ _ Prices _ _ _ payload_checked start out fin cost (reached_root _ _) Mh).
unfold function_body;cbn [guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as <-.
intros st r t j At Map E Nt W.
destruct(wd_arenas _ st 0 M B Un P (N.le_0_l _) (reached_trans _ _ _ _ _ _ AtH At))as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.


Print payload_price.
End QcKD.

Module Qb1x.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB Qvr Qb3 Qb0 Qc4 Qvt QaA.

Definition silent (_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn [reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon (n:N)(p:prog 64):option N:=
if before_call "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n) block_body=[(beacon_call_site,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote (from_beacon n) silent block_known block_body.


Theorem priced_head(start:state 64 HostMemory.HostMemory) n k:
reached_budget QG.entry_call start beacon_call_site n ->
region_quote (from_beacon n) silent block_known block_body=Some k -> reached_budget QG.entry_call start block_body k.
Proof.
intros R Q;refine(region_quote_sound (from_beacon n) silent block_known (reached QG.entry_call start)(fun _=>true) _ _ block_body k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(everywhere_reached QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply listed_regions_sound;rewrite one_cut;intros q m [E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Theorem priced_part(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->reached_budget root start block_bloom_call bloom_call_price ->
block_callees root start cost ->forall p n,
region_quote bloom_marks silent (known_env cost) p=Some n -> reached_budget root start p n.
Proof.
intros root M Bloom Calls p0 n0 Quote.
refine(region_quote_sound bloom_marks silent (known_env cost)(reached root start)(fun _=>true) _ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))block_calls)eqn:H.
+ intros [= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(everywhere_reached root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(block_bloom_mark q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(reached_selected block_bloom_mark _ _ _ _(proj1 M)At Mk)as In;change(List.In q(guest_sites block_bloom_mark QG.entry_call))in In;rewrite block_bloom_sites in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End Qb1x.

Module Qc8N.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qaza QIw QvI QaFf QdD QauA Qgw QaM0.
Import Qb3 QFU QH7 QJ Qahu QIx QvT Qu3 Qfn QkZ Qx3 Qq6 Qrg Qvt QEz QBM.
Import QaUj Q19 Q8V Qbmq QaZM QrC Qbce Q3Q QYr Qxh.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbuP QVF QG QaV QaBU QaW7 QbhO QbdX QbKM.
 
Import QbyB Qvr Qb3 Qb0 Qc4 Qvt Qb1x QbdV.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=function_body guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent (known_env c).
Definition item c a d (p:prog 64):=match p with
| panLang.Call (Some(None,None)) f _=>if bool_decide(f=system_name) then Some(statement_steps p+(a+0)) else if bool_decide(f=request_name) then Some(statement_steps p+(d+0)) else ordinary c p
| _=>ordinary c p end.
Fixpoint pool (c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
| O,_=>ordinary c p
| Datatypes.S j,Seq (While _ _) q=>prefix_grade 1(sum_grades (Some b)(pool c a b d j q))
| Datatypes.S j,Seq l q=>prefix_grade 1(sum_grades (item c a d l)(pool c a b d j q))
| Datatypes.S j,Dec _ _ _ q=>prefix_grade(statement_steps p)(pool c a b d j q)
| _,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables (c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:reached_budget QG.entry_call start block_bloom_call bloom_call_price.
Hypothesis Calls:block_callees QG.entry_call start c.
Hypothesis Sys:returns_paid C QG.entry_call start system_program a.
Hypothesis Req:returns_paid C QG.entry_call start request_program d.
Hypothesis Tx:returns_paid C QG.entry_call start tx_loop b.
Definition enough p v:=forall n,v=Some n ->returns_paid C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p (ordinary c p).
Proof.
intros Fl n Q;apply paid_flat;[exact Fl|exact(priced_part start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p (item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as [[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n [= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP guest_table request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n [= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP guest_table system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Lemma seq_ok l q x y:enough l x ->enough q y ->enough(Seq l q)(prefix_grade 1(sum_grades x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros [= <-];exact(paid_seq C QG.entry_call start l q i j (L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->enough q(pool c a b d j q)->enough (Seq l q)(pool c a b d (Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _ (item_ok _ F) Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:enough q(pool c a b d j q)->enough (Dec k sh e q)(pool c a b d (Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros [= <-];exact(paid_dec C QG.entry_call start k sh e q x (Q x eq_refl)).
Qed.
Lemma pool_end p:floor_ok p=true ->enough p(pool c a b d O p).
Proof. intro F;destruct p;exact(ordinary_ok _ F). Qed.
Lemma pool_loop q j:enough q(pool c a b d j q) ->enough (Seq tx_loop q)(pool c a b d (Datatypes.S j) (Seq tx_loop q)).
Proof. intro Q;refine(seq_ok tx_loop q (Some b) _ _ Q);intros n [= <-];exact Tx. Qed.
Local Opaque pool enough.
Theorem pool_ok:enough beacon_call_site (pool c a b d 15%nat beacon_call_site).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_end;vm_compute;reflexivity.
Qed.
End Block.
End Qc8N.

Module QcKE.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QbPE QMP QkZ QaYC Qwf QIx Q65 Qb3 QFU QHE.
Import Qx3 Qq6 Qrg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qvt.
Definition combined (p:prices) block:=p Attempt+p Init+p Header+block.
Definition joint_work (p:prices) block:=N.max (p Oversized) (entry_total p (combined p block)).
Definition joined_block (p:prices) n:=covered_starts(fun _ _ s0 k=>
block_callees QG.entry_call (set_clock k s0)(block_cost p) ->
reached_budget QG.entry_call (set_clock k s0) block_body n).
Theorem joint_cover p n:phases_ok p ->joined_block p n ->covered_work (joint_work p n).
Proof.
intros H BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808 (guest_input_length input)) as[Big|Fits].
{ apply(work_budget_mono input out (p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(work_budget_mono input out (entry_total p (combined p n)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped (set_clock k s0)) by (split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Try:reached_budget QG.entry_call (set_clock k s0) (function_body guestFn_run_attempt) (combined p n)).
{ destruct(request_admitted input) eqn:Allowed.
2:{ intros u r v w Path;pose proof(installed_attempt_admitted input ctxt s0 k u D Path);congruence. }
unfold request_admitted in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000) by(change(le64 input(payload_start input+412)<=200000000) in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k) by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _ (H Attempt));[exact(Use _ (H Init))|exact(Use _ (H Header))|].
apply(Use _ BlockReady).
- exact(block_costs_ok (set_clock k s0) p (Use _ (H PayloadTrie)) (Use _ (H SystemCall)) (Use _ (H Withdrawals)) (Use _ (H Requests))
(Use _ (H AccessList)) (Use _ (H AccessCheck)) (Use _ (H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (wrapper_chain_work _ _ _ Try)) as Whole.
exact(entry_from_main (set_clock k s0) _ Map Whole res t j Run ltac:(intros ->;exact Outcome) Work).
Qed.
End QcKE.

Module QdN4.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qa3F.
Import Qaz9.












Open Scope N_scope.
Local Opaque evaluate guest_table.



















Import QbPt.
Local Opaque root_lookup.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition heap_cap_cost available r1 r3 r4 w e L c:=declared_cost (count_word "sw") (declared_cost zero
(1+((scan_cost (below (strlit "i") (var "cap")) storage_row r1 L+c*(available))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:root_counts root start L.
Hypothesis Env:reached_env root start callee.
Hypothesis Wit:reached_budget root start (function_body guestFn_mpt_from_witness) w.
Hypothesis Rootp:paid C root start (function_body guestFn_mpt_root) za.
Hypothesis Space:forall s,reached root start cap_phrase s ->room s<=available.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start storage_row r1 ->reached_budget root start touched_row r3 ->
reached_budget root start account_row r4 ->reached_budget root start digest_phrase e ->
reached_budget root start cap_phrase (heap_cap_cost available r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(work_at s cap_phrase (heap_cap_cost available r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as (tab & pos & Tab & Slot & Fit).
destruct phrases as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & _).
destruct root_strides as (St & Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(declared_work root start);[exact R|];intros v V R1.
pose proof(read_table_count _ _ _ _ _ Tab Slot V)as ->.
apply(declared_work root start);[exact R1|];intros z Z R2;cbn [zero eval] in Z;injection Z as <-.
set(s2:=set_var (strlit "i") _ _)in *.
assert(Cap:has_word s2 (strlit "cap") pos)by(apply bind_other_word;[discriminate|apply bind_same_word]).
rewrite E2 in R2|-*.
apply seq_work_after.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")storage_row pos r1 L _ small _ _ _ Row1 _ M(bind_same_word _ _ _)Cap Fit))_).
- exact(f_equal (fun x=>snd(fst(fst(fst(fst(fst x)))))) St).
- intros st y;exact(var_kept "cap" storage_row pos st y (f_equal (fun x=>snd(fst(fst(fst(fst x))))) St)).
- intros st H;exact H.
- exact(f_equal (fun x=>snd(fst(fst(fst(fst(fst x)))))) St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact Initial. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(mapped_preserved _ _ _ _ Run M)as M3.
pose proof(local_kept (strlit "cap") _ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply bind_work;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3 (bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs & _ & Look & _).
assert(body=function_body guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP guest_table (strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(function_body guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:has_word s4 (strlit "cap") pos)by(rewrite Eq4;apply bind_other_word;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply local_write_tail;intros z Z Run4;cbn [zero eval] in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R4 (seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _ (strlit "i") (var "cap") touched_row acap_phrase pos r3 _ L);
[exact(f_equal (fun x=>snd(fst(fst(fst x)))) St)|exact small
|intros st y;exact(var_kept "cap" touched_row pos st y (f_equal (fun x=>snd(fst(fst x))) St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply bind_same_word|apply bind_other_word;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as (atab & apos & Atab & Aslot & Afit).
rewrite E6 in R6|-*;apply(declared_work root start);[exact R6|];intros av AV R7.
pose proof(read_table_count _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply local_write_tail;intros z Z Run7;cbn [zero eval] in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R7 (seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _ (strlit "i") (var "acap") account_row digest_phrase apos r4 e L);
[exact(f_equal (fun x=>snd(fst x)) St)|exact small
|intros st y;exact(var_kept "acap" account_row apos st y (f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply bind_same_word|apply bind_other_word;[discriminate|apply bind_same_word]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End QdN4.

Module Qc8O.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qcf QbR Qcv Qax Qf2 QgR QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qa3F.
Import QbPt Qvr Qamd Qaoh QakH QaHK.
Import QcKd.











Open Scope N_scope.
Local Opaque evaluate guest_table.



















Local Opaque root_lookup.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qcic QdN4.
Definition low_root_calc available L c za callee w:=
bind (heap_quote c callee no_marks (paying za) copy_slot) (fun d=>bind (heap_quote c callee (mslot (slot_fee c d)) (paying za) slot_row) (fun r=>bind (heap_quote c callee no_marks (paying za) pass_rest) (fun t=>
bind (heap_quote c callee (mark_at "pass" (pass_cost r L t)) (paying za) funding_tail) (fun b=>
bind (heap_quote c callee (at_mpt (fee b)) (paying za) storage_row) (fun r1=>
bind (region_quote no_marks no_loops callee touched_row) (fun r3=>bind (region_quote no_marks no_loops callee account_row) (fun r4=>bind (region_quote no_marks no_loops callee digest_phrase) (fun e=>
region_quote (mark_at "cap" (heap_cap_cost available r1 r3 r4 w e L c)) no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za available:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:root_counts root start L.
Hypothesis Env:reached_env root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:reached_budget root start (function_body guestFn_mpt_from_witness) w.
Hypothesis Rootp:paid C root start (function_body guestFn_mpt_root) za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start cap_phrase s ->room s<=available.
Lemma funded_root_paid n:low_root_calc available L C za callee w=Some n ->reached_budget root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>region_reached root start no_marks callee p m Env (unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn [marked_regions no_marks] in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst [[tag [key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d & Qd & Q);apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(b & Qb & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Copy:paid C root start copy_slot d) by exact(quote_marks C root start callee Env no_marks (paying za) Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _ (paying za) Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start pass_phrase (pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks (paying za) Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _ (paying za) Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks (pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start storage_row r1).
{ refine(quote_marks C root start callee Env _ (paying za) Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks (fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w available small Counts Wit Space r1 r3 r4 e Row1 (Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(region_reached root start _ _ replay n Env _ Q);apply listed_regions_sound;intros q m In.
rewrite(proj2(heap_root_marks 0 (heap_cap_cost available r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qc8O.

Module QdN5.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL.
Import QchU.
Import Qvr QaOJ QctO QcKc.
Import Qa3F QbPt Qcic QcKe.


















Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(function_body guestFn_compute_state_root).




Import Qav QeP Qdg Qt4 QctP Qc8O.
Definition state_at n:=low_root_calc n table_limit rate root_paid (over cached) capped_from_witness.
Definition state_fixed:N:=Eval vm_compute in match state_at 0 with Some k=>k|None=>0 end.
Print state_fixed.
Eval vm_compute in rate.
Definition size_ok n:bool:=match state_at n with Some k=>k=?state_fixed+rate*n|None=>false end.
Lemma base_correct:dead_cost replay<=state_fixed.
Proof. vm_compute;discriminate. Qed.
Example sizes:List.forallb (fun i=>size_ok (N.of_nat i*16777216)) (List.seq 0 17)=true.
Proof. vm_compute;reflexivity. Qed.
End QdN5.

Module QdN6.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QPN Qa3F QbCp QbPv Qc8J QeU QcE Qaa QJ Qae.
Theorem ridge_budget {F} root (start:state 64 F) limit b:(forall s,reached root start ridge s->blocks s<=limit)->reached_budget root start trie_row b ->
let g:=fst trie_row_parts in let c:=statement_steps (While g trie_row) in
reached_budget root start (While g trie_row) (c+(c+b)*(1+limit)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert (Bound:h<=c+(c+b)*rank s).
{ eapply (ranked_fine_work statement_steps g trie_row (fun st k=>mapped st /\ reached root start (While g trie_row) st /\ k=rank st) b);
[|exact(conj M (conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u [Map [At ->]] G nz clk B nt.
assert(Row:reached root start trie_row (dec_clock st)) by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price (dec_clock st) res u j Row Map B nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
- exfalso;exact(no_continue_checked trie_row eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with (w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(indexed_blocks (dec_clock st) u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
End QdN6.

Module Qct6.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ QJ.
Import QH7 QPN Qxh.
Import QKz Qb9t QwX.
Import Q3Q QdN6 QbPv QbCp.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row (g:exp 64)(body:prog 64):=Some((statement_steps(While g body)+row)*(1+limit)).
Definition ridge_work (update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using (ridge_extra(340+update))(sized_trie_prices update digest)(function_body guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold function_body;cbn [guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn [ridge_extra prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root (start:state 64 F) b:
(forall s,reached root start ridge s->blocks s<=limit)->reached_budget root start trie_row b ->
reached_loops root start (ridge_extra b)(function_body guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold function_body;cbn [guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(ridge_budget root start limit b Lim Row).
Qed.
Local Opaque trie_row sized_trie_prices ridge_extra trie_trip_limit guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root (start:state 64 F) update digest:
(forall s,reached root start ridge s->blocks s<=limit)->
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_budget root start (function_body guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(sized_trie_prices_valid _ _ _ _ U R) as Env.
apply(reached_quote_with_loops root start (ridge_extra(340+update))(sized_trie_prices update digest) Env);
[apply ridge_loop;[exact Lim|];exact(reached_quote_sound root start _ _ Env trie_row _ (default_loops _) (sized_trie_row_reflects update digest))|exact(ridge_reflects update digest)].
Qed.


End VariableRoom.
End Qct6.

Module QbPw.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qf2 Qnl Qju Qck QcK Qax QbPv.
Fixpoint rest_after (n:nat)(p:prog 64):prog 64:=match n,p with
|Datatypes.S j,Seq _ q=>rest_after j q
|_,_=>p end.
Definition final_part:=rest_after 5%nat tx_loop_tail.
Example tail_checks:
check_marks [] final_part=true /\ writes_other_heap final_part=true /\
excludes_site mem_init_mark after_fork_routine final_part=true /\
forallb(excluded_entry ridge_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem tail_ridge_floor {F}(s t:state 64 F) low:code s=guest_table ->
pointer_property (above_floor low) s ->
reached final_part s ridge t -> pointer_property (above_floor low) t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks & Pure & NoMem & Table).
destruct output_floor_checks as(_ & Closed & _).
refine(runtime_heap_floor final_part s low C _ ridge_mark Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoMem Site) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
Import QeU QbCp Qa3F Qvr Qxa Qct6.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->
reached final_part s ridge t ->blocks t<=(room s+6)/8.
Proof.
intros M (l & h & P & _ & Hi) At.
destruct(tail_ridge_floor s t (w2n h) (proj1 M) (ex_intro _ h (conj P (conj (N.le_refl _) Hi))) At)as(g & Q & Low & High).
rewrite(room_at s h P Hi).
unfold blocks,lift,heap_credit;rewrite Q;cbn [ValWord].
rewrite(proj2(N.leb_le (w2n g)(w2n heap_limit)) High).
destruct(N.ltb_spec(w2n heap_limit)(w2n heap_limit-w2n g));[lia|].
apply N.Div0.div_le_mono;lia.
Qed.
Theorem tail_trie_budget {F}(s:state 64 F) update digest:mapped s ->has_heap s ->
reached_budget final_part s (function_body guestFn_mpt_set) update ->
reached_budget final_part s (function_body guestFn_mpt_root) digest ->
reached_budget final_part s (function_body guestFn_build_mpt_indexed) (ridge_work ((room s+6)/8) update digest).
Proof.
intros M H;apply ridge_trie_budget;intros t;exact(tail_blocks s t M H).
Qed.
End QbPw.

Module QdN7.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qf2 Qnl Qju Qck QcK Qax QbPv.
Import QbPw QctP QOY.
Example tail_checks:
check_marks [] final_part=true /\ writes_other_heap final_part=true /\
excludes_site mem_init_mark after_fork_routine final_part=true /\
forallb(excluded_entry cap_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem tail_cap_phrase_floor {F}(s t:state 64 F) low:code s=guest_table ->
pointer_property (above_floor low) s ->
reached final_part s cap_phrase t -> pointer_property (above_floor low) t.
Proof.
intros C Floor Path;destruct tail_checks as(Marks & Pure & NoMem & Table).
destruct output_floor_checks as(_ & Closed & _).
refine(runtime_heap_floor final_part s low C _ cap_mark Table Marks Pure Floor _ _ Path eq_refl).
intros p st args Site Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoMem Site) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
Import QeU QbCp Qa3F Qvr Qxa Qct6.
Theorem tail_blocks {F}(s t:state 64 F):mapped s ->has_heap s ->
reached final_part s cap_phrase t ->room t<=room s.
Proof.
intros M (l & h & P & _ & Hi) At.
destruct(tail_cap_phrase_floor s t (w2n h) (proj1 M) (ex_intro _ h (conj P (conj (N.le_refl _) Hi))) At)as(g & Q & Low & High).
rewrite(room_at s h P Hi),(room_at t g Q High);lia.
Qed.
End QdN7.

Module Qb1y.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QOY QajA.
Import QbA Qyw Qoq QgO Qfz.
Import QgH Qaa.

Import QajV Q19 QajB Qacq Q1q QJ Qaa.
Import QakH Qamd Qaht.
Import QaoO Qanv Qt4 Qxh Q8V.
Import QanL.
Import QchU.
Import Qvr QaOJ QctO QcKc.
Import Qa3F QbPt Qcic QcKe.


















Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(function_body guestFn_compute_state_root).




Import Qav QeP Qdg Qt4 QctP Qc8O.
Import QdN5 QbPw Qxa.

Definition bucket x:=(N.min (x+depth+100) (251658241+depth))/16777216+1.
Definition space x:=bucket x*16777216.
Lemma reflect_size n:size_ok n=true ->state_at n=Some(state_fixed+rate*n).
Proof. unfold size_ok;generalize (state_at n) (state_fixed+rate*n);intros [k|] v H;[apply N.eqb_eq in H;now subst|discriminate]. Qed.
Lemma state_ready x:state_at (space x)=Some(state_fixed+rate*space x).
Proof.
assert(L:bucket x<=16).
{ unfold bucket;pose proof(N.Div0.div_le_mono _ _ 16777216 (N.le_min_r (x+depth+100)(251658241+depth)))as A.
change ((251658241+depth)/16777216) with 15 in A;lia. }
pose proof sizes as S;rewrite List.forallb_forall in S.
specialize(S (N.to_nat(bucket x)) ltac:(apply List.in_seq;lia));rewrite N2Nat.id in S.
exact(reflect_size _ S).
Qed.
Definition root_slope:N:=120000000000000.
Definition root_base:=state_fixed+root_slope*(depth+100+16777216).
Definition root_local s:=root_base+root_slope*(Qxa.room (s:state 64 HostMemory.HostMemory)).
Lemma bucket_bound x:N.min (x+depth+100) (251658241+depth)<=space x<=x+depth+100+16777216.
Proof.
unfold space,bucket;pose proof(N.div_mod (N.min (x+depth+100) (251658241+depth)) 16777216 ltac:(discriminate)).
pose proof(N.mod_lt (N.min (x+depth+100) (251658241+depth)) 16777216 ltac:(discriminate));lia.
Qed.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over capped_from_witness state_fixed cached.
Theorem state_root_low:covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call (set_clock k s0) final_part s -> mapped s ->has_heap s -> reached_budget final_part s replay (root_local s)).
Proof.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ covered_root_counts(covered_both _ _ cached_prices_ok (covered_both _ _ from_witness_capped (covered_both _ _ (funded_mpt _ rate_covers) root_heap_paid)))))).
intros input ctxt s0 k ((D&Facts) & Counts & Env & Bw & Fund & Rootp) s Site Ms H en r t j At0 M E Good Work.
pose proof(reached_trans _ _ _ _ _ _ Site At0)as At.
set(x:=Qxa.room s);destruct(bucket_bound x)as[Lo Hi].
assert(Price:state_fixed+rate*space x<=root_local s)by(unfold root_local,root_base;change rate with root_slope;unfold root_slope,x in *;lia).
refine(N.le_trans _ _ _ _ Price).
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)(N.le_trans _ _ _ base_correct (N.le_add_r _ _))).
- refine(funded_root_paid replay en table_limit rate capped_from_witness root_paid (space x) (over cached)_(Counts en At _)_ _ _ _ _ _ _ _(state_ready x)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+ vm_compute;reflexivity.
+ vm_compute;reflexivity.
+ intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+ intros s1 As;exact(Rootp s1(reached_trans _ _ _ _ _ _ At As)).
+ intros s1 As M1;exact(shifted _ _ _ _(Fund s1(reached_trans _ _ _ _ _ _ At As)M1)).
+ intros s1 As;refine(N.le_trans _ _ _ _ Lo);apply N.min_glb.
{ pose proof(QdN7.tail_blocks s s1 Ms H (reached_trans _ _ _ _ _ _ At0 As))as Bound.
unfold Qa3F.room,lift,x,Qxa.room in *;destruct(N.ltb _ _);lia. }
apply cap_space.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M0 & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M0 B(live_saved_pairs_sound _ (proj1 M0) Sites))as(Un & P).
exact(cap_arenas _ s1 0 M0 B Un P (N.le_0_l _) (reached_trans _ _ _ _ _ _ At As)).
Qed.
End Qb1y.

Module QdN8.
Import QaIB.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa6r Qgz.
Import QbO2 QcE Qhx QaM QdV QcM QaF QaN.
Local Abbreviation row:=Qapg.bloom_log_row.
Local Abbreviation rows:=Qapg.bloom_rows.

Import Qb7U Q0T Qfz QD9 QKx Q0H Qaza QboW QtR.
Definition clear_bloom:=dynamic_clear(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match function_body guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@fine_budget F statement_steps clear_bloom 1000000.
Proof.
refine(goes_budget F sharp_log_table 4 _ [] _ (sharp_log_table_ok F) _).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,dynamic_clear,loc;open_step;gwalk;try solve[settle|few_bytes].
all:known_prices;unfold after in *;lia.
Qed.
Lemma bloom_return F:@fine_budget F statement_steps (panLang.Return(Const(n2w 0))) 2.
Proof.
refine(goes_budget F [] 2 _ [] _ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qayq.
Lemma count_by_budget {F}(s:state 64 F) logs:
64*log_count_at s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,log_budget.
generalize (log_data_at s logs) as d;intro d.
generalize (log_count_at s logs) as n;intro n.
rewrite <-(N2Nat.id n) at 1.
induction (N.to_nat n) as [|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn [row_prefix];unfold row_size_at;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front out) ->
receipt_budget s logs<=w2n heap_limit ->
Qfz.work_at s (function_body guestFn_logs_bloom) 56000000000000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=56000000000000000000-2000000).
assert(Q:Qfz.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply seq_work_after;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Lu:has_word u(strlit "logs")logs)by(unfold has_word;rewrite L;exact Logs).
assert(Preserve:forall a,receipt_source front out a ->memory u a=memory s a).
{ intros a (_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(log_layout_frame s u _ _ Data Preserve)as(Layout & Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n heap_limit)with 2952790016 in Budget.
apply declaration_work_sound;intros n Nv p Pv i [= <-].
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatS.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
change(p=ValWord(log_data_at u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(log_data_at u logs))d)).
assert(Init:row_inv head hp out st pad front logs (log_count_at u logs)(log_count_at u logs)).
{ assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Su:keccak_scratch_layout u st pad front)by(unfold keccak_scratch_layout;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold log_count_at;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(seq_work_after rows (panLang.Return(Const(n2w 0))) head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(statement_steps rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (Q r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdN8.

Module QcKF.
Import QaIB.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.

Import QaQD Qbhv QaMU Qayq Qati QaD6.


Import QaqF QaUc Qaob QbfK Qau.


Import Qa7 QJ Qat QaOY QaQD.

Import QbO1 QdN8 Qa6r Qfz.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qfz.work_at (set_locals ls(dec_clock en)) p 56000000000000000000.
Import Qayq.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
w2n buf<=w2n hp ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
receipt_budget s logs<=w2n heap_limit ->
lreach (receipt_bloom_scope g yes no) s receipt_bloom_call en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(lexical_alloc s en (strlit "bloom")(Const(n2w 256)) _ 256 hp M H Fit ltac:(vm_compute;reflexivity) eq_refl R)
as(b & Mb & L & Mem & Hb & Room & Top & Body & G).
pose proof(bloom_lexical_site _ _ _ _ _ Body)as ->.
assert(Ob:has_word en(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:has_word en(strlit "logs")logs)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:keccak_scratch_layout en st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh (vs & Args & Look & _).
cbn [OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qfz.work_at ?e _ _=>set(entry:=e)end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
refine(priced_bloom entry _ hp st pad front logs (conj Mb(conj O(conj Hb(conj Layout(conj Top(conj (N.le_trans _ _ _ Fit Cap) Room)))))) B _ _).
all: destruct(log_layout_frame s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D & C & Bounds & Cells) & Same).
2: rewrite Same;exact Budget.
assert(Shift:forall a,receipt_source front buf a ->receipt_source front hp a).
{ intros a (Hi & Free);split;[exact Hi|unfold log_cell_free in *;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P & A & Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QcKF.

Module QdN9.
Import QaIB.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Import QaQD QaxE Qbku.

Import QaqF Qbv0 Qati Qayq QaD6.
Import QbFh QbO1 QcKF Qa7.

Theorem lexical_fields {F}(s t:state 64 F) buf hp st pad front guard g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(QdS.lreach_seq _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Status & Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(QdS.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Bad|(v & Advance & Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(status_frame s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(QdS.lreach_seq _ _ _ _ _ Tail2)as[(Bad & _)|[Bad|(x & Word & Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(QdS.lreach_seq _ _ _ _ _ Tail3)as[(Bad & _)|[Bad|(y & Inc & Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
assert(Lv:has_word v(strlit "logs")logs)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:has_word y(strlit "logs")logs)by(unfold has_word;rewrite(framed_sound(strlit "logs")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,receipt_source front buf a ->memory y a=memory s a).
{ intros a (_&Free);unfold log_cell_free in Free;rewrite Area by lia;apply W;lia. }
destruct(log_layout_frame s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout (proj1 Room) Ly DataY ltac:(rewrite Eq;lia) Scope).
Qed.
End QdN9.

Module QdOa.
Import QaIB.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdG Qa1 Qarz QcS Qhl Qau Qci Qfo Qes.
Import QGx QUv.
Import Parameters.

Import Q9f QaEh Q6J QaZ QGx QUv.
Import QaDK QaFm Qgz.
Import QaB QaxE QaFn QaBS Qsh.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGp QcM QaM Qau QaU Qaj.
Import ast.
Import Qad QaQC Qaq9 QazR Qae QapU QsU QeJ QbT QaG Qa1 Qag QmI.
Import QaSv Qj6 Qah Qij.
Import QaTx Qls.
Import Qapg QaOY.
Import QaQD QaxE Qbku.
Import Qbv0 Qbl QnO.

Import QM6 QbFh Qati Qayq QaqF QaD6.

Import QbO1 QcKF QdN9 Qa7 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F) hp st pad front logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
lreach (function_body guestFn_encode_receipt) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(QdS.lreach_deccall _ _ _ _ _ _ _ _ Run)as[(Bad & _)|(pc & ls & sh & val & mid & (vs & Args & Look & _) & Bound & _ & Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(logs_bound_return entry mid logs val Le (proj1(proj2(proj2 Re))) Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:has_word b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b receipt_alloc_size=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold receipt_alloc_size;cbn [eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(lexical_alloc b t (strlit "buf")receipt_alloc_size _ (receipt_budget s logs+400) hp Mb Hb Fit Small Sz Alloc)as(c & Mc & Lc & Mcb & Hc & Room & Top & Body & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qlr.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(start & Read & Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qlr.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad & _)|(p & Read & Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(Qlr.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad & _)|(w & _ & Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair) head receipt_bloom_call t)in Fields.
assert(Lh:has_word head(strlit "logs")logs).
{ unfold head,d,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,receipt_source front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(log_layout_frame s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia) Layout A P Lh Rh ltac:(lia) Fields).
Qed.
End QdOa.

Module Qc8P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv QcS Qa9 Qaf.
Import Qax Qch Qcd Qm8 Qcv Qnl QcC QbR Qdz Qck ProtectedGlobal QaO QcK Qju Qf2 QakP.
Import QyS QM6 QH8 Qij Qah QbT Qap QK4 QjU QaG.

Import QvS QavN QbdE QaqF Qati.

Import Qbb7 QcIR QdOa QcKF.
Theorem receipt_bloom_bound {F}(s en:state 64 F) out:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
receipt_log_inputs en ->
forall t,reached (function_body guestFn_encode_receipt)en (function_body guestFn_logs_bloom)t ->
Qfz.work_at t (function_body guestFn_logs_bloom) 56000000000000000000.
Proof.
intros M Floor (Physical & Layout) At Inputs t Path.
destruct(encoder_entry_heap s out M Floor en At)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(bloom_at_encoder en t (proj1 Me) Path)as(u & ls & rt & Lex & Ent & ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End Qc8P.

Module QdOb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qaza Qatk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.

Import QacI Q4E.
Definition finish_steps (vs:list (panSem.v 64)):N:=match vs with [panSem.Val (Word d);panSem.Val (Word p)]=>800+copy_steps(w2n (p-(d+n2w 9))%w)|_=>800 end.
Definition finish_out(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=
match vs,v with
|[panSem.Val(Word d);panSem.Val(Word p)],panSem.Val(Word x)=>
exists h:word 64, 1<=w2n h /\w2n h<=9 /\ x=(h+(p-(d+n2w 9)))%w
|_,_=>False end.
Theorem finish_list_spec F:@spec_ok F (strlit "rlp_finish_list") (priced finish_steps finish_out).
Proof.
eapply(body_ok F [(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)] 20);[tables;[exact(list_header_len_spec F)|exact(memcpy_spec F)|exact(encode_list_header_spec F)]|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr];destruct vs as [|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn [finish_steps] in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=copy_steps ?a|-_=>progress change a with (w2n (p-(d+n2w 9))%w) in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|cbn[finish_out];eexists;split;[|split;[|reflexivity]];unfold word_in in *;lia]].

Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) string_put);(strlit "rlp_finish_list",priced finish_steps finish_out)].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(encode_bytes_spec F)|exact(finish_list_spec F)]. Qed.

Lemma pushed_end(d p h:word 64):
((d+(h+(p-(d+n2w 9))))+n2w 9)%w=(p+h)%w.
Proof.
rewrite (WORD_ADD_COMM d), <-!WORD_ADD_ASSOC, WORD_SUB_ADD, WORD_ADD_COMM. reflexivity.
Qed.
Lemma finished_range(d p h:word 64):
9<=w2n(d+n2w 9)%w /\ w2n(d+n2w 9)%w<=w2n p -> w2n p<=domain_top+100 ->1<=w2n h ->w2n h<=9 ->
w2n(d+(h+(p-(d+n2w 9))))%w+9=w2n p+w2n h.
Proof.
intros A B C D.
destruct (sum_cases (d+(h+(p-(d+n2w 9))))%w (n2w 9)) as [E|E];
rewrite pushed_end, sum_value, (literal_value 9) in E by (unfold wrap,domain_top in *;lia).
- lia.
- destruct (sum_cases d (n2w 9))as [L|L];rewrite(literal_value 9)in L by(unfold wrap;lia).
+ unfold domain_top,wrap in *;pose proof(below_wrap(d+(h+(p-(d+n2w 9))))%w);unfold wrap in *;lia.
+ unfold domain_top,wrap in *;pose proof(below_wrap(d+(h+(p-(d+n2w 9))))%w);unfold wrap in *;lia.
Qed.
End QdOb.

Module QcKG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qaza Qatk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.

Import QacI Q4E.
Import QdOb.
Definition enc_price:N:=60000000000000.
Definition enc_state p n logs dst (a0:N) (l:env) (_:world) a:=exists i q,inside p (8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000*i+200*N.min (w2n(q+n2w 9)%w) (domain_top+200).
Definition topics_state p n lg d i q log r nt a (l:env) (_:world) b:=exists j t w,
l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=domain_top+100 /\w2n r+9<=w2n t /\b+100*w2n r<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn [vc turn panSem.ValWord ev evs word_of words_of op_word fresh name_eqb str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env function_body panLang.body
ZIP map List.map fst snd List.app rev List.rev call_vc spec_of priced returns cost_only pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy [pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with |- _ /\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:copy_steps n<=1000000000000.
Proof. unfold copy_steps,domain_size;lia. Qed.
Lemma short_string n:string_steps n<=1000000000000.
Proof. unfold string_steps,domain_size;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with |- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with |- 800+copy_steps ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=
unfold after,enc_price,domain_top in *;
repeat match goal with
| H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H (short_finish vs))as B;clear H
| H:?c<=string_steps ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H (short_string n))as B;clear H
end;
repeat match goal with
| H:?c<=1100000000000 |- _=>revert H
| H:?c<=1000000000000 |- _=>revert H
end;
clear - Cost Small Rest Pay; intros;lia.
Theorem enc_work F:@fine_budget F statement_steps (function_body guestFn_encode_logs) enc_price.
Proof.
refine(goes_budget F enc_table 6 _ [strlit "dst";strlit "logs"] _ (enc_table_ok F) _).
intros vs w L;destruct vs as [|d [|lg [|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k) by(intros ? ? k H _;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=enc_price) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as [[lg]|?|? ?];destruct d as [[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize (word_at w (lg+n2w 0)%w) (word_at w (lg+n2w 8)%w);intros p n.
apply(open_loop(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a (i & q & In & -> & Pay);reduce;pose proof(inside_size _ _ In) as Top;unfold domain_size in Top.
assert(Rest:a<=46000000000000)by(unfold domain_top in *;lia).
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in *;
try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H (short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,string_steps,domain_size in *;lia].
values.
match goal with |- goes ?T (Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(open_vc T m p l w a kx kb kn kr eq_refl _) end.
match goal with |- context [Seq (While _ _) ?q] => set (tail:=q) end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,string_steps,domain_size in *;lia].
change (w2n(n2w 20:word 64)) with 20 in *.
cbn [string_put] in H3.
destruct H3 as (L & _ & _ & Hi & Fit).
apply(open_loop(topics_state p n lg d i q (word_at u (p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w (word_at w' (word_at u (p+n2w i*n2w 8)%w+n2w 16)%w) a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,domain_top in *;lia.
- pose proof(literal_value 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value (q+n2w 9)%w w0 ltac:(unfold wrap,domain_top in *;lia)) as Early.
pose proof(sum_value (q+n2w 9+w0)%w (n2w 9) ltac:(unfold wrap,domain_top in *;lia)) as Later.
unfold after,string_steps in *;lia. }
intros l v b (j & t & old & -> & Small & Grow & Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,domain_top in *;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,domain_top,string_steps,domain_size in *;lia].
destruct v0 as [[x]|?|? ?];cbn [string_put] in H6;try solve[tauto].
destruct H6 as(_ & _ & Lo & _ & Safe).
change (w2n(n2w 32:word 64)) with 32 in *.
enc_reduce;split;[apply Hx;unfold after,domain_top,enc_price,string_steps in *;lia|].
exists (j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,domain_top in *;lia).
split;unfold after,string_steps in *;lia.
- unfold tail;enc_reduce.
repeat first [progress values|unknown|match goal with |- _ /\ _=>split| |- forall _,_=>intro end];
try exact I;
try solve[apply Hx;tail_pay Cost Small Rest Pay].
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
cbn[finish_out]in H5,H11;destruct H5 as(h & A & B & Eq);destruct H11 as(g & C & Dg & Eg).
cbn[string_put]in H9;destruct H9 as(_ & _ & Data & _ & Room).
clear - Pay Fit Cost Grow Small H3 H8 H10 A B Eq C Dg Eg Data Room.
unfold domain_top in *.
pose proof(literal_value 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value (q+n2w 9)%w w0 ltac:(unfold wrap;lia))as E0.
pose proof(sum_value (q+n2w 9+w0)%w (n2w 9) ltac:(unfold wrap;lia))as E1.
assert(E2:w2n(q+n2w 9+w0+w1)%w+9=w2n t+w2n h).
{ rewrite Eq;apply finished_range;unfold domain_top;lia. }
pose proof(sum_value (q+n2w 9+w0+w1)%w w2 ltac:(unfold wrap;lia))as E3.
rewrite Eg,pushed_end,(sum_value _ g) by(unfold wrap;lia).
cbn[finish_steps panSem.ValWord]in H3,H10.
unfold copy_steps in H3,H10.
rewrite sub_value in H3,H10 by lia.
unfold after,string_steps in *;lia.
Qed.
End QcKG.

Module Qcio.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEw QaN QaF QfZ Qay Qdv Qcd QaiS QU5 QXv QbA QGW QS6 Qa0 Qbm QaiH Q9X Qcj QcR Qb3 QpU QtE QEN Qms QdX QkJ QIj QRd QG3 QM5 QbN QdK Qbx Q0K Qcy QGp QS5 QTB Qfd Qcs QcH Qie QcA Qwo QqZ Qkr QaR Qcz QuQ QeX Qaq QU6 QmM QAr Qpb Qh5 Qdd QeO QyM QUW QrQ QbX QrY QlE QpC QcB Qs1 Qdi QiX QqT QLq Qka Qa2 QaD QaX QXn Qo0 QeC Qjr Qs9 QhZ QTu QJ9 Qzp QaA QtU Q7a QtY Qey QoR Qkc Q7I QlO QsH Qby Q2G QF9 QOv Qmf QoX Qj1 Qlg QnH QrL QCN QqP Qd0 QdJ Qb4 QKN Qhh Ql9 Qgn Qh4 Qr9 QrA QlR Qn0 Q7A QQL QOW QbG Quh Qkm QCB QbH Q8H Qb0 Qfe QBm Qzm Qxn QvQ QpF QQw Q8N QJT Qni QRk QM4 QOd QaAX Qa1C Q1T QaVt Qa0h Qqw QmA Qa1B QaHW Qat Qce QaG QbP QaC QfS QeY Qdj QcD Qba QaI Qbs Qch Qjd Qf3 QbJ Qga QfH QbZ Qem QHe QafX QaM QjM QiO Qio QeZ Qb6 Qbu Qbl Qt5 QeR QbC Qbo QbK Qao QhW QakP QtA QES Qo4 QaG7 QaX5 QK4 QkD Qaqu Qoo Qv9 Qa1K QJG QaMx Qfq Qaj QH8 QavN QaQP QaN9 Qaj2 QarC QdL QpL QbS ProtectedGlobal QaAo QvS Qbt Qx1 Qa2Q QaGT Qo9 QWS QyF QUa QjG Qh2 QjF QTS Qaks QaXu QaR4 QkL QbL QbV Qdh Q2g Qcx QkM QhU Q3O Qvb Q3D Qb7 QY Qah QZM Qap QaT QcP Qtl Qp3 QNF Qab QjS Qc9 QFH QFw Qam Qad QsN QcJ Qcc QYd QT1 Qew Qcb Qbb Qbr QjU QkX QZU Qhc QhX QjK QdW Qau Q5P Q5F Qdo QmB QhL QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qg0 Qae Qpa Q3P Qag Qik QE7 Qac QVV Qbj Qbq Qbc QHD Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex Q70 Q4U Q1Q QbT QaY Qak8 QlG QadR Qim Qhq QVD QaQ Qh1 Qpm QqS QhY Qjm QapQ Qkf Qha Qgo QkF QZI Qagu Qars QabT QasG Qaq4.
Import QfO.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai QaL Qan QbY QaV Qax QaB QvP Qa5 QbB QiT QcI QcZ Qbi QcK Qck QyS Qbb7 QaH QaO Qdx QBb QMc Q2H.
Import Qaf Qda Qd8 QabE QcN QMG.
Import Basic HostMemory.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QOX QVO Qt4 QC1 QatH.
Import QbaB Qbcg.
Import Qc8P QcKG Qchn QaKV QKe QUS Q19 QdD Qxh QYr Qao.
Import QbY Qax Qbr QaV Qan Qaa QiT Qa5 QvP Qbu Qa3B.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(function_body guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match counted_quote (full_over receipt_table) 2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:counted_quote (full_over receipt_table) 2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en (function_body guestFn_logs_bloom)t ->Qfz.work_at t (function_body guestFn_logs_bloom) 56000000000000000000) ->
reached_budget enc en enc receipt_price.
Proof.
intro Bloom;refine(reached_counted_quote enc en _ 2 (full_over_ok enc en receipt_table _) enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn [fst snd] in *.
- assert(E:p=function_body guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=function_body guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply everywhere_reached,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=outside_transaction_entry f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(declaration_origin enc_header enc_name)(functions guestAst)=true /\forallb(excluded_entry(disallowed_parent enc_header (fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent enc_header (fun _=>false))(fun _=>true)QG.entry_call=true /\enc_header enc=true /\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true /\before_cut out_mark enc_call calls_no_enc QG.entry_call=true) /\
guest_sites out_mark QG.entry_call=[message_continuation] /\
(forallb(excluded_entry enc_call later_calls)(functions guestAst)=true /\
forallb(fun p=>excludes_site enc_call later_calls p)(guest_sites tx_merge_marker QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller (start en:state 64 HostMemory.HostMemory):panSem.code start=guest_table ->reached QG.entry_call start enc en ->
exists caller,reached QG.entry_call start message_continuation caller /\reached receipt_prefix caller enc en.
Proof.
intros C At;destruct encoder_checks as((D & P & Top & Hit & Off) & (Closed & Init) & Only & Ex & Tail).
destruct(reached_incoming enc_header (fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)
as(site & v & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> & _);exact N).
assert(Bad:before_cut out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> & _).
- destruct kind as[[dst [[tag [key h]]|]]|];reflexivity.
- reflexivity. }
destruct(reached_cut _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q & u & Cut & Ru & Way).
pose proof(reached_selected _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(path_code _ _ C _ _ Ru)as Cu.
destruct(call_before_mark tx_merge_marker _ _ _ _ Way)as[(site1 & R1 & K1)|(m & t & Mm & R1 & R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(Qhk.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(reached_trans _ _ _ _ _ _ Ru R1)as Rm.
pose proof(reached_selected _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(excluded_reach enc_call later_calls Ex _ _ _ _ (path_code _ _ C _ _ Rm) Tail R2);congruence.
Qed.
Theorem covered_receipt:covered_budget enc receipt_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (receipt_callers_all covered_facts covered_histories)));intros input ctxt s0 k (Facts & Callers).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en (proj1 M) At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
refine(receipt_work en _ en r t j (reached_root _ _) Me E Ok W).
exact(receipt_bloom_bound caller en out (path_mapped _ _ _ _ M Rc) Floor Sponge Way (Inputs I en Way)).
Qed.


Print receipt_price.
End Qcio.

Module QdOc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Import QacI QaUi Q4E QaM1.
Import Q19 Q8V.
Import QbjJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qctk.
Definition loaded_auth (vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with [panSem.Val(Word p)]=>ordinaryDomain (p+n2w 40)%w|_=>False end.
Lemma auth_reads F:@spec_ok F (strlit "auth_payload_len") (returns loaded_auth).
Proof.
eapply(body_ok F [(strlit "tx_u256_encoded_len",cost_only 483);(strlit "rlp_word_encoded_len",cost_only 126)] 10).
- repeat (apply specs_cons;[eapply row_spec;[found|vm_compute;reflexivity]|]);apply specs_nil.
- found.
- reflexivity.
- intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_auth_payload_len;walk;try apply Hx.
match goal with |-match ?e with _=>_ end=>destruct e;[apply Hr;exact H1|exact I]end.
Qed.
End QdOc.

Module QcKH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Import QacI QaUi Q4E QaM1.
Import Q19 Q8V.
Import QbjJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qctk.
Import QdOc.
Definition auth_specs:specs:=[(strlit "auth_payload_len",priced (fun _=>2000) (fun vs v=>True /\loaded_auth vs v));(strlit "rlp_list_header_len",cost_only 200)].
Lemma auth_specs_ok F:@specs_ok F auth_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold auth_specs.
apply specs_cons;[apply both_ok;[change(@spec_ok F (strlit "auth_payload_len")(cost_only 2000));refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|apply auth_reads]|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|apply specs_nil].
Qed.
Definition auth_len_price:N:=2000000000000.
Theorem auth_len_work F:@fine_budget F statement_steps (function_body guestFn_auth_list_payload_len) auth_len_price.
Proof.
refine(abstract_budget auth_specs 30 _ [strlit "recs";strlit "n"] _ (auth_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|b [|n [|? ?]]];try discriminate L;clear L.
unfold auth_len_price in Hx.
destruct b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_auth_list_payload_len,auth_specs;walk;try solve[apply Hx;nums].
1:apply(open_loop (fun l _ a=>exists i p,l=[(strlit "i",ValWord (n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 40)%w 120 i /\a<=100+5000*i)).
1:{ exists 0; eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & -> & Ch & Co);pose proof(chain_top (b+n2w 40)%w 120 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:True /\ loaded_auth _ _ |- _=>destruct D as(_ & D);cbn[loaded_auth]in D;exact(place_next _ 120 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QcKH.

Module QcKI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Import QacI QaUi Q4E QaM1.
Import Q19 Q8V.
Import QbjJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qctk.
Lemma word_assoc (a b c:word 64):(a+(b+c))%w=((a+b)+c)%w.
Proof. rewrite <-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition access_len_price:N:=2000000000000.
Theorem access_len_work F:@fine_budget F statement_steps (function_body guestFn_access_list_payload_len) access_len_price.
Proof.
refine(abstract_budget list_specs 30 _ [strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|b [|n [|? ?]]];try discriminate L;clear L.
unfold access_len_price in Hx.
destruct b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_access_list_payload_len,list_specs;walk;try solve[apply Hx;nums].
1:apply(open_loop (fun l _ a=>exists i p,l=[(strlit "i",ValWord (n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=100+1000*i)).
1:{ exists 0; eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & -> & Ch & Co);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
rewrite word_assoc in H;exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ H)). }
all:stuck Hx.
Qed.
End QcKI.

Module Qcip.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Import QacI QaUi Q4E QaM1.
Import Q19 Q8V.
Import QbjJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcKH QcKI.
Definition list_specs:specs:=[(strlit "access_list_payload_len",cost_only 2000000000000);(strlit "auth_list_payload_len",cost_only 2000000000000);(strlit "auth_payload_len",cost_only 2000);
(strlit "tx_put_u256",cost_only 13100);(strlit "rlp_encode_word",cost_only 390);(strlit "rlp_list_header_len",cost_only 200);(strlit "rlp_encode_list_header",cost_only 390);
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) (fun vs v=>string_put vs v /\string_source vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D1 (access_len_work F))|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D2 (auth_len_work F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D4 (put_wide F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(string_spec F)|apply specs_nil].
Qed.
Definition grants_price:N:=18000000000000.
Theorem grants_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_authorizations) grants_price.
Proof.
refine(abstract_budget list_specs 30 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 32)%w 120 i /\a<=2000000010000+60000*i)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co);pose proof(chain_top (b+n2w 32)%w 120 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain (_+_+n2w 32)%w |- _=>exact(place_next _ 120 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
Definition access_price:N:=5300000000000000000000.
Theorem access_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) access_price.
Proof.
refine(abstract_budget list_specs 60 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=2000000010000+4000000000000*i)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with |- goes _ _ (While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_) _ ?t _ _ _ _=>
assert(Start:t<=a+3000) by nums;revert Start;generalize t;intros t0 Start;
apply(open_loop (fun l _ e=>exists j p q,l=[(strlit "j",ValWord (n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];
intros l u' e (j & p' & q' & -> & Ch' & Co');pose proof(chain_top keys 32 j eq_refl Ch') as Top';unfold domain_size in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_ /\string_source [_;_;panSem.Val(Word (n2w 32))] _ |- _=>destruct S as [_ S];unfold string_source in S;specialize(S ltac:(vm_compute;discriminate)) end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(place_next _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(inside_place _ _ S _) end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain (_+_+n2w 16)%w |- _=>exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
End Qcip.

Module Qciq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.
Import QacI QaUi Q4E QaM1.
Import Q19 Q8V.
Import QbjJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcKH QcKI.
Definition list_specs:specs:=[(strlit "access_list_payload_len",cost_only 2000000000000);(strlit "auth_list_payload_len",cost_only 2000000000000);(strlit "auth_payload_len",cost_only 2000);
(strlit "tx_put_u256",cost_only 13100);(strlit "rlp_encode_word",cost_only 390);(strlit "rlp_list_header_len",cost_only 200);(strlit "rlp_encode_list_header",priced (fun _=>390) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) (fun vs v=>string_put vs v /\string_source vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D1 (access_len_work F))|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D2 (auth_len_work F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D4 (put_wide F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[exact(encode_list_header_spec F)|].
apply specs_cons;[exact(string_spec F)|apply specs_nil].
Qed.

Ltac cursor_nums:=
repeat match goal with
| H:written _ _ _ _ |- _=>cbn[written dst_arg word_in]in H;destruct H as(? & ? & ?)
| H:string_put _ _ /\ _ |- _=>destruct H as(H & _);cbn[string_put]in H;destruct H as(? & ? & ? & ? & ?)
end;
unfold domain_top,wrap in *;
repeat rewrite sum_value in * by (unfold wrap;lia);
nums.
Definition access_price:N:=20000000000000.
Theorem access_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) access_price.
Proof.
refine(abstract_budget list_specs 60 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;cursor_nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=2000000010000+400*w2n p /\w2n p<=domain_top+100)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co & Pc);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;cursor_nums|split;intro G;walk].
all:try solve[apply Hx;cursor_nums].
match goal with |- goes _ _ (While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_) _ ?t _ _ _ _=>
assert(Start:t<=a+3000) by cursor_nums;revert Start;generalize t;intros t0 Start;
apply(open_loop (fun l _ e=>exists j p q,l=[(strlit "j",ValWord (n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=2000000009000+400*w2n p /\w2n p<=domain_top+100));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]|];
intros l u' e (j & p' & q' & -> & Ch' & Co' & Pc');pose proof(chain_top keys 32 j eq_refl Ch') as Top';unfold domain_size in Top' end.
reduce;split;[apply Hx;cursor_nums|split;intro G';walk].
all:try solve[apply Hx;cursor_nums].
- match goal with S:_ /\string_source [_;_;panSem.Val(Word (n2w 32))] _ |- _=>pose proof(proj2 S)as Source;unfold string_source in Source;specialize(Source ltac:(vm_compute;discriminate)) end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|split;cursor_nums]].
refine(place_next _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(inside_place _ _ S _) end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|split;cursor_nums]].
match goal with D:ordinaryDomain (_+_+n2w 16)%w |- _=>exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
End Qciq.

Module Qb1z.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import Qa9 QGU Qat QZ Qau Qaq QaB Qdk Qaj QaC QaI.
Import QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QgE QpE.
Import QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import QmZ.
Import QiR Qaa QbQ Qba.
Import QBs.
Import Qsz.
Import QaN QNB QgH Qq2 QbO QFu QmC QrD Qfm QaT QhS QbA QfP Qug.
Import QcE QaF QN QT QU QQ.
Import Qbf QJ Q1s QIu QbW.
Import QtR QLO Qayt Q4m Qamc QW9 QamE Qaoe Qaof Qaq6 QUS.
Import Qacq QE9 Qq6 Qrg Qvt.
Import QaYs QayV Q1q Qa1d QaR7.
Import QYr Qgw QdD Q19 QaZM QasI QbO0 QbaA QaM1 QbjJ QaI9 Qb0F QrV Qxh Qg3 Qarw Q4n QaoN Qvr QKe.
Import Qcip Qciq QaKV Qaqq.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step (l:list(mlstring*N)) f:=match FLOOKUP guest_table f with None=>l|Some(_,(p,_))=>
match counted_quote (full_over l) 2 p with Some n=>(f,n)::l|None=>l end end.
Import QcKH QcKI.
Definition signing_plan:=List.map strlit ["tx_encode_bound";"tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::(strlit "auth_list_payload_len",auth_len_price)::(strlit "access_list_payload_len",access_len_price)::message_list.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque guest_table full_prices counted_quote full_over.
Lemma signing_step_ok l f:List.Forall (given_on root start) l ->List.Forall (given_on root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|] eqn:D;[|exact G].
destruct(counted_quote _ 2 p)as[n|] eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn [fst snd] in *;rewrite D in D0;injection D0 as <- <- <-.
exact(reached_counted_quote root start _ 2 (full_over_ok _ _ l G) p n Q).
Qed.
Theorem signed_list_ok:List.Forall (given_on root start) message_list ->List.Forall (given_on root start) signed_list.
Proof.
intros G;rewrite <-signed_list_checked.
apply (fold_property signing_step (List.Forall (given_on root start)) signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|constructor;[|constructor;[|exact G]]]].
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (grants_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (auth_len_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (access_len_work F)).
Qed.
End Over.
Eval vm_compute in List.map snd (List.firstn 15 signed_list).
End Qb1z.

Module QcKJ.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qg3 QG Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import QYr Qxh QdD QaF QQ QJ Qvr QKe.

Import QaKV QaRc QRA QUS Q19 QaGc QaEa QbO5 Qq6 Qvt QBM QbW QJ Qarw Qgw Q4n.
Import Qa1d QaR7 Q1q Qt4 Qrg Qbf QabU QamV QakG Qaov Qac0 Qakl.
Open Scope N_scope.
Import Qaqq QayV QUS Qcte QaOI QbPl QaqJ QRA QaGc.
Import QaW8 QbFY.
Local Opaque evaluate guest_table guestAst evaluate_decls low_rate.
 

Import QaZS QaNQ Q4n QLO QaoN.
Definition grant_fee:N:=12084783354616.
Lemma grant_checked:given_price (normal_lookup grant_low) "recover_authority" grant_fee=true.
Proof. vm_compute;reflexivity. Qed.
Theorem grant_work F:@fine_budget F statement_steps (function_body guestFn_recover_authority) grant_fee.
Proof.
refine(env_price grant_low "recover_authority" _ _ _ ltac:(vm_compute;reflexivity) grant_checked).
unfold grant_low;apply sink_sound;[exact(sign_env F)|].
apply List.Forall_app;exact(conj(grant_rows_ok F)(sharp_rows_ok F)).
Qed.
Definition grant_map:=(auth_map marked_given) |+ (strlit "recover_authority",grant_fee).
Definition grant_flat:N:=3132472433735148822218.
Print grant_flat.
Lemma marked_checked:is_some(low_rate low_byte grant_map)grant_flat=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_at_rate C n:is_some(low_rate C grant_map)n=true ->signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid C QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) n).
Proof.
intros Q O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(function_body guestFn_set_delegation)s C grant_map _ n(is_some_eq _ _ Q)s(reached_root _ _)).
refine(QUS.put_given _ _ _ (strlit "recover_authority",grant_fee) (with_sign_ok _ _ _(upper_env(function_body guestFn_set_delegation)s marked_given Gm)) _).
refine(given_one _ _ "recover_authority" _ _ _ (everywhere_reached _ _ _ _ (grant_work _)));vm_compute;reflexivity.
Qed.
End QcKJ.

Module QdOd.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcE QaF QN QT QU QQ QdD Qgw.
Import QtR QLO Qarw Qayt Q4m Qamc QW9 QamE Qaoe Qaof Q4n QaoN.
Import Qg3.
Import QaNQ QD9 Q71 QacI Qatk.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.

Import SourceSemantics.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import Q4E QxI QdD QcE Qxh QuK.
Import Qxz Qhv Qg6 Qa1 Q0S Qji QacH QH7.
Import QKx Qain QacI Q71 Qatk Q0H QaZS QaCP.
Import QcJ2.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Lemma short_hash x:x<136 ->sharp_steps x=one_block.
Proof. intro H;unfold one_block,sharp_steps;rewrite N.div_small by exact H;reflexivity. Qed.
Definition one_block_value:N:=48856.
Lemma one_block_eq:one_block=one_block_value. Proof. vm_compute;reflexivity. Qed.
Lemma cancel_start (b x y z:word 64):(b+x+y+z-b)%w=(x+y+z)%w.
Proof. rewrite <-!WORD_ADD_ASSOC,(WORD_ADD_COMM b),WORD_ADD_SUB;reflexivity. Qed.
Lemma low_sum (x y:word 64) A B:w2n x<=A ->w2n y<=B ->A+B<?wrap=true ->w2n(x+y)%w<=A+B.
Proof. intros X Y W;apply N.ltb_lt in W;rewrite sum_value;lia. Qed.
Lemma known_hash p out:sharp_price [p;panSem.Val(Word(n2w 64:word 64));out]=one_block_value.
Proof. unfold sharp_price;rewrite(short_hash(w2n(n2w 64:word 64))eq_refl);exact one_block_eq. Qed.
Lemma short_payload p (b x y z h:word 64) out:w2n x<=41 ->w2n y<=29 ->w2n z<=9 ->w2n h<=9 ->
sharp_price [p;panSem.Val(Word(b+x+y+z-b+(h+n2w 1))%w);out]=one_block_value.
Proof.
intros X Y Z T;rewrite cancel_start;unfold sharp_price.
pose proof(low_sum _ _ _ _ X Y eq_refl)as A;pose proof(low_sum _ _ _ _ A Z eq_refl)as B;pose proof(low_sum h(n2w 1)9 1 T(N.le_refl 1)eq_refl)as C;pose proof(low_sum _ _ _ _ B C eq_refl)as D.
rewrite(short_hash _(N.le_lt_trans _ _ 136 D eq_refl));exact one_block_eq.
Qed.
Local Opaque sharp_steps.


Theorem signer_work F:@fine_budget F statement_steps (function_body guestFn_recover_authority) signer_fee.
Proof.
refine(goes_budget F signer_specs 60 _ [strlit "auth"] _ (signer_specs_ok F) _).
intros vs w L;destruct vs as [|au [|? ?]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=signer_fee);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=signer_fee).
assert(Hx:forall k,k<=signer_fee ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=signer_fee ->kr v w' k) by(intros ? ? k H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=signer_fee) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_recover_authority,signer_specs;cbn [function_body body].
lwalk.
all:try solve[apply Hx;unfold after,signer_fee,put_steps in *;lia|apply Hr;unfold after,signer_fee,put_steps in *;lia].
all:repeat match goal with
|H:_<=string_steps(w2n(n2w 20)) |- _=>change(string_steps(w2n(n2w 20:word 64)))with 1200 in H
|H:_<=copy_steps(w2n(n2w 20)) |- _=>change(copy_steps(w2n(n2w 20:word 64)))with 700 in H
|H:written 1 41 _ _ |- _=>destruct H as (_ & _ & H)
|H:written 1 9 _ _ |- _=>destruct H as (_ & _ & H)
|H:word_in 1 9 _ |- _=>destruct H as (_ & H)
|H:string_put _ _ |- _=>destruct H as (_ & _ & _ & H & _);change(w2n(n2w 20:word 64)+9)with 29 in H
end.
all:repeat match goal with
|H:_<=sharp_price [_;panSem.Val(Word(n2w 64));_] |- _=>rewrite known_hash in H
|H:_<=sharp_price [_;panSem.Val(Word(?b+?x+?y+?z-?b+(?h+n2w 1))%w);_] |- _=>rewrite short_payload in H by assumption end.
all:try solve[apply Hx;unfold after,signer_fee,put_steps,one_block_value,curve_fee in *;lia|apply Hr;unfold after,signer_fee,put_steps,one_block_value,curve_fee in *;lia].

Qed.
End QdOd.

Module QcKK.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qqc QJ Qaf Qaa QG QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 QaO Ql0 QnN Qan QbR Qjh Qjs Qax Qbc Qis Qkt QcG Qak Qav QhN QcC Qe6 QgY Qcf Qb3 Qao Ql9 Qab QaI Qdv QgR Qay QaY Qdg QeP QeY QaM2 QaNh QfS QcE Qbs QaN QaF Qac QgQ Qai QbJ Qhi Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qg3 QG Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Import QYr Qxh QdD QaF QQ QJ Qvr QKe.

Import QaKV QaRc Q19 QaEa QbO5 Qq6 Qvt QBM QbW QJ Qarw Qgw.
Import Qa1d QaR7 Q1q Qt4 Qrg Qbf QabU QamV QakG Qaov Qac0 Qakl.
Import Qaqq QayV QUS Qcte QaOI QbPl QaqJ QRA QaGc.
Import QaW8 QbFY.
Import QaZS QaNQ Q4n QLO QaoN.
Import QcJ2 QdOd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls low_rate.
 
Definition signer_map:=(auth_map marked_given) |+ (strlit "recover_authority",signer_fee).
Local Transparent low_rate.
Definition signer_flat:N:=Eval vm_compute in match low_rate low_byte signer_map with Some n=>n|None=>0 end.
Local Opaque low_rate.
Print signer_flat.
Lemma marked_checked:is_some(low_rate low_byte signer_map)signer_flat=true.
Proof. vm_compute;reflexivity. Qed.
Theorem signer_at_rate C n:is_some(low_rate C signer_map)n=true ->signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid C QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) n).
Proof.
intros Q O;refine(covered_map _ _ _ (covered_both _ _ O sign_marked));intros input ctxt s0 k (G & Clear) s At.
assert(Gm:List.Forall (given_on (function_body guestFn_set_delegation) s) marked_given).
{ constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(function_body guestFn_set_delegation)s C signer_map _ n(is_some_eq _ _ Q)s(reached_root _ _)).
refine(QUS.put_given _ _ _ (strlit "recover_authority",signer_fee) (with_sign_ok _ _ _(upper_env(function_body guestFn_set_delegation)s marked_given Gm)) _).
refine(given_one _ _ "recover_authority" _ _ _ (everywhere_reached _ _ _ _ (signer_work _)));vm_compute;reflexivity.
Qed.
Theorem signer_delegation:signing_given ->
covered_starts(fun _ _ s0 k=>returns_paid low_byte QG.entry_call (set_clock k s0) (function_body guestFn_set_delegation) signer_flat).
Proof. exact(signer_at_rate _ _ marked_checked). Qed.
End QcKK.

Module QcKL.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.

Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaW6 Qa6u QbZ QbB QaZO.
Import HostMemory.
Import Qx3 Qq6 Qrg Qvt QBM QVE QatH Qt4 QC1 Q6H.

Import Qac Qq6 Qrg Qt4 QVO Qao Qaf QaBL Qbmr QbfN QbjN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa4Z QbCe Qb8p QbjS Qaht Qxa.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid tx_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at tx_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QcKL.

Module QdOe.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.

Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaW6 Qa6u QbZ QbB QaZO.
Import HostMemory.
Import Qx3 Qq6 Qrg Qvt QBM QVE QatH Qt4 QC1 Q6H.

Import Qac Qq6 Qrg Qt4 QVO Qao Qaf QaBL Qbmr QbfN QbjN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qa4Z QbCe Qc7a QcJx Qaht Qxa.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid tx_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at tx_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(rate_at witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(paid_inside _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdOe.

Module Qc8Q.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa5B Q2U QxN Qbb Qbr QaV QG Qaf QJ QQ QT QN Qan Qaz Qav Qak QaH Qae Qha Qa6 Qh4 Qani QaKE QbY QNU Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import Q2U QxN Qcb QKm Qbb Qbr QdW QaV Qdc Qah QG Qaf QJ QQ QT QN Qaz Qbv QfE Qav Qak QaH Qae Qex QwE Qha Qq1 Qh4 Qa6 QcL.
Import QbH3 QbgC QL9 Qa6T Qa8d Qao Qoj QaQK QbsT QaE QaS QaJ Qbgs QaD QY QjU Qbd.
Import Qg9 QU Qaw QaxA Qac0 QaQ Qrt Qfz.

Import Qbo0 QagN Qakl Qc6Y Qxa Qar Qhw.
Theorem live_clear_price {F}(en:state 64 F) bs pl rows n bo arr tx log builder msg fence first outer src addr:
mapped en ->storage_key_order bs tx ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
count_live tx outer src en ->bounded_inners en src ->has_word en(strlit "addr")addr ->
Qfz.work_at en counted_destroy_body marked_price.
Proof.
intros Me Order Key (R & Reads & Floors & Links) (hp & H & Hi & _ & Ts & Slot & Row & Owned) Rows Addr.
refine(destroy_credit_work en Qakl.inner_limit _ _ Me _ eq_refl).
- intros u Visit.
refine(mark_ready en u bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) Me Visit _).

destruct(reached_incoming setter_header (fun _=>false) named_setter (proj1 setter_incoming_checked) (proj2 setter_incoming_checked)
counted_destroy_body en u (function_body guestFn_htab_set) (proj1 Me) eq_refl eq_refl Visit eq_refl)
as(site & caller & Prior & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
destruct(indexed_storage_clear_reached_call en caller site (strlit "htab_set")args bs pl rows n bo arr tx log builder msg fence first
Me R Reads Floors Order Key Links Prior Called eq_refl)as(Tables & _).
exact(runtime_message_tables_same_data caller (set_locals ls(dec_clock caller)) bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
- exists 0,hp;split;[exact H|lia].
- exists tx,(table_address outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
refine(linked_outer_values en hp outer _ _ eq_refl Row _).
refine(owned_terminal_mono _ _ _ _ _ _ Owned);intros v(r & In & <- & Width);exact(Rows r In Width).
Qed.
End Qc8Q.

Module QdOf.
Import QatB QbJn QbNR Qgk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaDR QkM QbwK QbwL Qbtf Qbdf QbwM QVW QiY Q1e Qas QY QT QL9 QaKE QU Qbqo QpJ QaE QQ Qa6 Qab QJ Qac Qag Qaa QN Qha QG Qaz QaTL Qbv QaJ.
Import QacD.
Import Qq1 Qs0.
Open Scope N_scope.

Import Qzy QaQf QblL Qgk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.


Import Qbl Q1I QkM QaUM Qjw Qak5 Qa7c QiY QFl Q1e Qafi QY QT QyY Qa23 QU QpJ QaE QQ Qa6 Qab QNU QJ QhL Qac Qag QdL Qazi QaSC QaH QCh QN Qar QG Qaz Qbv QaJ Qad Qgo Qxt QaS Qwx.
Import QacD.
Import Qq1 Qs0 Qbqq.
Open Scope N_scope.


Import QdM Qa4 Qan Qao Qaou QbdI Qbar Q3E QatB Q4K Qas Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
 
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbaF Qbo0 Qbo1 Qcq4 QVD QbZM QagN ReceiptHistoryRelocationStep Q0d Qaaa Q5G Qzy QyY QKy.
Import Qaws Qc8Q.
Section Steps.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Lemma settlement_relocate (s t:S):history_relocation_step log s t bs tx msg fence first ->iterator_move low s t bs tx msg fence first.
Proof.
intros R;destruct Layout as(_ & _ & _ & LT & _).
exact(count_iterator_relocation s t low bs tx msg fence first log ltac:(lia) High R).
Qed.
Lemma settlement_data (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros A B C (Live & Inner);split;[exact(count_live_data s t _ _ _ A B C Live)|].
exact(reserve_move s t low bs tx msg fence first src(settlement_relocate s t(history_relocation_data log s t bs tx msg fence first A B C))Inner).
Qed.
Theorem commit_live (en:S)ca:
mapped en ->has_word en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->
forall e,reached commit en clear_storage e ->Pk e /\L e.
Proof.
intros Map Addr CK Initial Live.
pose proof(proj1 Map)as Code.
pose proof Layout as(Order & _ & Before & After & _).
set(builder:=BuilderKeyBuffer buf).
set(P:=fun x:S=>Pk x /\Key x ca /\L x).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D B C (Q & K & I).
exact(conj(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first u v D B C Q)
(conj(packet_key_keep bs tx log msg fence first u v ca(history_relocation_data log u v bs tx msg fence first D B C)K)
(settlement_data u v D B C I))). }
assert(Leaves:forall a f xs x b ls rt o v,commit_leaf f=true ->reached commit en a x ->calls_here a f xs ->
QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(b,call)=(o,v) ->finish_or_error o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(entry_reached _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
destruct Inv as(Q & Read & I).
pose proof Q as((Tables & Indexes & Ordered & Linked) & _ & (J & C & K) & _).
assert(End:Pk v /\history_relocation_step log u v bs tx msg fence first /\iterator_directory_step u v tx).
{ unfold commit_leaf in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qc8.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(write_finish(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value & ->);rename Eval0 into Eval.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx Code Visit Ts)as(tab & key & val & _ & Link & T & E & V).
pose proof(modify_state_commit_journal_key en u ca Code Addr Visit)as Eq.
change(has_word u(strlit "key")ca)in Eq;unfold has_word in E,Eq;rewrite Eq in E;injection E as <-.
destruct(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v ca val value
(path_mapped _ _ _ _ Map Visit) Q Read (ex_intro _ tab(conj Link T)) Eq V Eval)as(N & Move).
exact(conj N(conj Move(count_iterator_jset en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Eval))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qc8.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(write_finish(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value & ->);rename Eval0 into Eval.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(packet_destroy O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v value Mu Q Eval)as(N & Move).
exact(conj N(conj Move(count_iterator_destroy u v bs pl rows n bo arr tx log builder msg fence first value Mu Tables Indexes Ordered Linked Order K Before After J C Eval))). }
destruct End as(N & Move & Dir).
exact(conj N(conj(packet_key_keep bs tx log msg fence first u v ca Move Read)
(directory_advance O ws item bs pl rows n bo arr tx log buf msg fence first u v low outer src N Dir(settlement_relocate _ _ Move)I))). }
intros e To.
assert(Pe:P en)by exact(conj Initial(conj CK Live)).
destruct(tree_site_called site_body site_table site_loops commit en P 0(fun _=>false)commit_leaf Map(fun u v _=>Same u v)
(fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))
as[Done|[(a & x & Bad & _)|(a & x & f & xs & b & ls & rt & Leaf & Ax & Here & Enter & _ & Px & In)]];[exact(conj(proj1 Done)(proj2(proj2 Done))) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold commit_leaf in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qc8.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(jset_entry_only(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_ & ->).
exact(conj(proj1 Px)(proj2(proj2 Px))).
- pose proof(Qc8.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(destroy_entry_only(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_ & ->).
exact(conj(proj1 Px)(proj2(proj2 Px))).
Qed.

Theorem commit_live_price (en:S)ca:
mapped en ->has_word en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->
cheap_destroys commit en.
Proof.
intros M A K Q Live e R.
destruct(commit_destroy_address en e (proj1 M) R)as(addr & Arg).
destruct(commit_live en ca M A K Q Live e R)as((Idx & _ & (_ & _ & Sk) & _) & Dir & Bound & _).
exact(live_clear_price e bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first outer src addr (path_mapped _ _ _ _ M R) (proj1 Layout) Sk Idx Dir Bound Arg).
Qed.
End Steps.
End QdOf.

Module QdOg.
Import QaoU QaGE QQ3 Qgk Qak5.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QkH Qjw Qasf QatB QUj QacD Qavz Qavy Qvb QRO QiY QxP Qc1 QT4 QE7 QfE Qas QT Qyj QU Qal6 Qap QaT Qak QHp QQ QcP Qtl Qp3 Qab Qai QJ Qc9 Qac Qag Qaqk QarX QuX Qrl QEF Qpa Qaa QN Qam Qha QG Qaz.
Import QaEx Qik Qah Qbb QjK QcJ Qcc QhX Qhc Qvw Qbr QaV Qaf.
Open Scope N_scope.
Import QFN QxE Qar.
Import QJ QFA QF4 QeM QdM Qaou Q3E Qarx QKy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL QajH QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbK Qae.
Import QN.

Import QLr QaM.
Import QU QZ Qeg Qav3 Qar1 QaPL Qata.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Q49 Qbmu QbaF QbjO Q0d Q3b Qa5 Qc9 QiT.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaws QdOf.
Section Setter.
Variables(T:prog 64)(reach:list funname).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(through_entry [strlit "modify_state_commit"] destroy_mark(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qax.excludes_site destroy_mark(no_destroy reach)body=true.
Hypothesis site_table:forallb(Qax.excluded_entry other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qax.excludes_site other_commit(in_list reach)body=true.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem paid_writer input ctxt s0 k caller (s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start message_continuation caller ->witness_cache_after_workspaces start ws ->
at_prefix start caller body s ->mapped s ->has_word s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys body s.
Proof.
intros D start U P Rc Work Base M Addr Amount Init.
assert(Read:forall g z val,reached body s getter g ->state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(prefix_inside start caller body s getter g Base V)as(A & Site).
exact(paid_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val
D U P Rc Work A Site (path_mapped _ _ _ _ M V) Arg
(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init) Get). }
refine(cheap_through [strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qc8.entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.excluded_reach _ _ site_table body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2: destruct Case as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh0 & Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in *.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:has_word u(strlit "addr")ca).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn [extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(path_code _ _ (proj1 M) _ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca
(Read g z val Visit E Arg Get) Fresh Frame)as(Q & K & Live).
exact(commit_live_price O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u ca (path_mapped _ _ _ _ M At) A K Q Live).
Qed.
End Setter.
End QdOg.

Module QcKM.
Import QaoU QaGE QQ3 Qgk Qak5.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QkH Qjw Qasf QatB QUj QacD Qavz Qavy Qvb QRO QiY QxP Qc1 QT4 QE7 QfE Qas QT Qyj QU Qal6 Qap QaT Qak QHp QQ QcP Qtl Qp3 Qab Qai QJ Qc9 Qac Qag Qaqk QarX QuX Qrl QEF Qpa Qaa QN Qam Qha QG Qaz.
Import QaEx Qik Qah Qbb QjK QcJ Qcc QhX Qhc Qvw Qbr QaV Qaf.
Open Scope N_scope.
Import QFN QxE Qar.
Import QJ QFA QF4 QeM QdM Qaou Q3E Qarx QKy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL QajH QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbK Qae.
Import QN.

Import QLr QaM.
Import QU QZ Qeg Qav3 Qar1 QaPL Qata.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Q49 Qbmu QbaF QbjO Q0d Q3b Qa5 Qc9 QiT.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbKo QaRd Qbo1 Qbo0 Qa6v Q5G.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Definition wipe:prog 64:=panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")].
Lemma erase_eq:erase=Seq wipe(writer_body cleared_rest).
Proof. reflexivity. Qed.
Import Qaws Qc8Q QdOg.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Theorem paid_credit input ctxt s0 k caller (s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start message_continuation caller ->witness_cache_after_workspaces start ws ->
at_prefix start caller credit s ->mapped s ->has_word s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys credit s.
Proof.
destruct create_through as(A & B & C & E).
exact(paid_writer create_rest account_reach create_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca).
Qed.
Lemma paid_wipe s ca:mapped s ->Pay ca s ->cheap_destroys wipe s.
Proof.
intros M Pay0 e R.
destruct(reached_step _ _ _ _ R)as[[E _]|(p & t & E & Next)];[discriminate E|].
unfold wipe in E;inversion E;subst.
destruct(destroy_binds s _ p ls rt(proj1 M)H5)as(-> & addr & A).
set(u:=set_locals ls(dec_clock s))in *.
destruct(destroy_entry_only u (function_body guestFn_destroy_storage)e (proj1 M)Next ltac:(vm_compute;reflexivity))as(_ & ->).
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as((Idx & _ & (_ & _ & Sk) & _) & _ & L0 & B & _).
exact(live_clear_price u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first outer src addr M (proj1 Layout) Sk Idx L0 B A).
Qed.
Theorem paid_erase input ctxt s0 k caller (s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start message_continuation caller ->witness_cache_after_workspaces start ws ->
at_prefix start caller erase s ->mapped s ->has_word s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys erase s.
Proof.
intros D start U P Rc Work Base M Addr Amount Pay0 e R.
rewrite erase_eq in Base,R.
destruct(step_seq wipe (writer_body cleared_rest)s destroy_mark (function_body guestFn_destroy_storage) e eq_refl eq_refl R)as[Inside|(m & Run & Later)].
{ exact(paid_wipe s ca M Pay0 e Inside). }
destruct(plain_call_exit _ _ s None m Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
destruct(destroy_binds s _ b ls rt(proj1 M)En)as(-> & _).
set(u:=set_locals ls(dec_clock s))in *.
assert(V:reached (Seq wipe(writer_body cleared_rest))s (function_body guestFn_destroy_storage)u).
{ eapply reached_child;[eapply reached_child;[constructor|apply seq_left_run]|apply called_run with(rt:=rt);exact En]. }
pose proof(reached_trans _ _ _ _ _ _ (proj2 Base)V)as Site.
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(Q & K & Live).
destruct(packet_destroy O ws item bs pl rows n bo arr tx log buf msg fence first Layout u t v M Q Ev)as(N & Move).
pose proof(helper_advance O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u t _ v low outer src
D U P Site M Q (or_introl eq_refl) ltac:(intros H;contradiction H;reflexivity) Ev N Low High Move Live)as Lt.
set(z:=set_locals(locals s)t)in *.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t z ca eq_refl
(conj N(conj(packet_key_keep bs tx log msg fence first u t ca Move K)Lt)))as PayZ.
assert(Z:reached (Seq wipe(writer_body cleared_rest))s (writer_body cleared_rest)z).
{ eapply reached_child;[constructor|apply seq_right_run;exact Run]. }
pose proof(prefix_inside start caller _ _ _ _ Base Z)as Bz.
destruct cleared_through as(A & B & C & E).
refine(paid_writer cleared_rest account_reach cleared_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller z ca D U P Rc Work Bz (path_mapped _ _ _ _ M Z) Addr _ PayZ e Later).
exact(conj(proj1 Amount)(conj(proj1(proj2 Amount))(code_hash_word input ctxt s0 k _ z D(proj2 Bz)))).
Qed.
End Charges.
End QcKM.

Module QcKN.
Import QkL.
Import QvP QbL Qar QbV Qdh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q2g Qik QkF Qcx QkM QhU Q3O Qvb Q3D Qb7 QY QT Qah QU QZM Qap QaT Qak QQ QcP Qtl Qp3 QNF Qab Qai QjS Qaf QJ Qc9 Qpa Qaa QFH QaH QaQ QFw QN Qam QG Qad QsN.
Import QcJ Qcc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import QYd QT1 Qew Qa5 Qcb Qbb Qbr QaV QbY QjU QiT QkX QZU Qhc QhX QjK QdW Qau QaL.
Import Q5P Q5F Qdo QmB QhY QhL Qha QaJ Qs0 Qaz QaE Qa6 Qbv Qas Qc1 QE8 Qar Qaw QaS Qxt Qgo Qg0 Qae Qpa Qhq Q3P Qag Qik QE7 Qac.
Import QVV.
Import Qbj.
Import Qao Qbo Qan QK4 Qf2 QgR Qcv QbR QfZ Qbq Qbc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0d Q7i QsS QGS QGw Q0R QGh QGT Q6G Qbk QZ QxP ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT4 Q5n Qyj Qcf QaP Q60 Q36 QU.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Q7P Q5G Q99 Q8c Qaan Qaaa QaaU Q90 QabE QabF Qacc QaaF QacF Q3b QadQ Q9e Q3r Qaao Qaex.
Import QcK QaC Qac QaI Qax QvS QQK QHD QJk QJO QES QaAo QQ1 QPf QQH.
Import QdS QbT Qaj QSL Qv9 QTv QM6 Qqw QaL QlG Qck.
 
Import QbaF QcsW Qbmu QbjO QbPc QbKq Qb0R Q70 QaRd Q49 QjU QdM Qc9 Qav QbKi.

Import SourceSemantics.
Import QcI4 Qchp QadR Q4U.
Import Q1Q Qc6m Qc6n Qc6o QbKp QbFP Qc6p QlH QdS Qbmv QavG QKy.
Import QbaB Qmd.
Import Qaws QcKM.
Section Clear.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis Pairs:saved_pair_words QG.entry_call start 0.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Let Ends:=fun p s r t (_:reached QG.entry_call start p s) (_:evaluate(p,s)=(r,t))=>N.le_0_l (clock t).
Local Abbreviation Query:=(QbaB.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QbaB.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Ends).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Local Abbreviation R:=(row_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation I:=(scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation Mc:=(path_mapped _ _ _ _ M0 Root).
Import QaB Qaos Qa7.
Local Abbreviation Scan:=(proj1(proj2(proj2(proj2(proj2 Storage))))).
Lemma clear_both p u f args b ls rt:clear_effect f args=true ->calls_here p f args -> reached receipt_prefix caller p u ->
R u -> L u -> QJ.entry_call u f args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock u)) /\
forall v t,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof.
intros Good Here At Inv Live Enter.
destruct(clear_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W del p u f args b ls rt Good At Inv Enter)as(Q & key & K & Addr).
unfold clear_effect in Good;apply andb_true_iff in Good as(G & _);apply bool_decide_spec in G;subst f.
pose proof(path_mapped _ _ _ _ Mc At)as M.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as A.
pose proof(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins tx_merge_marker message_continuation caller p u _ args b ls rt At Here Enter))as Site.
destruct(settlement_shape input ctxt s0 k true u args b ls rt D(proj1 M)Enter Site)as(-> & Shape).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u en key eq_refl(conj Q(conj K Live)))as Ini.
split.
- exact(paid_erase O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key D U Pairs Root World(conj A Site)M Addr Shape Ini).
- intros v t Run.
destruct(paid_erase_return O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key t v D U Pairs Root World(conj A Site)M Addr Shape Ini Run)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals u)t)eq_refl eq_refl eq_refl L0).
Qed.
Lemma item_live p u b ls rt v z:reached receipt_prefix caller p u -> L u ->
QJ.entry_call u(strlit "htab_item")item_args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->L(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros At Live (vs & A & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ Mc At)as M;rewrite(proj1 M)in Look.
pose proof(receipt_read_env(strlit "htab_item")eq_refl vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u (set_var(strlit "s")v(set_locals(locals u)z))Data Dt Bt Live).
Qed.
Definition at_row s:=R s /\ L s.
Lemma row_full_keeps p u f args b ls rt v t:clear_effect f args=true ->calls_here p f args -> reached receipt_prefix caller p u ->
at_row u -> QJ.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->at_row(set_locals(locals u)t).
Proof.
intros Good Here At (Inv & Live) Enter Run;split.
- exact(clear_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W del Writers p u f args b ls rt v t Good Here At Inv Enter Run).
- exact(proj2(clear_both p u f args b ls rt Good Here At Inv Live Enter)v t Run).
Qed.
Definition in_scan s:=I s /\ L s.
Lemma step_live p s t:del<>n2w 0 ->scan_step p=true ->reached receipt_prefix caller p s ->in_scan s ->evaluate(p,s)=(None,t) ->in_scan t.
Proof.
intros Nz Step At (Inv & Live) Run;split.
- exact(step_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan p s t Nz Step At Inv Run).
- destruct(step_shape p Step)as(sh & q & -> & Keep & _).
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qmd.normal_bind_clock _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")item_args b ls rt)as Enter.
assert(Types:shape_of v=sh /\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_ && _)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1 & S2).
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(item_live _ s b ls rt v z At Live Enter Call)as Lv.
assert(Final:at_row u).
{ refine(keeps_sound[strlit "del";strlit "s"]no_prog clear_effect receipt_prefix caller at_row _ _ row_full_keeps q Keep _ u Next (conj Row Lv) Tail).
- intros x y G M Be Lo (Ix & Lx);split.
+ exact(row_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del x y G M Be Lo Ix).
+ exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x y G M Be Lx).
- intros p0 x y Bad;discriminate Bad. }
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u (leave_local s u(strlit "s"))eq_refl eq_refl eq_refl(proj2 Final)).
Qed.
Definition after_item:=match deletion_row with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition has_item:=match after_item with Seq(If g _ _) _=>g|_=>panLang.Const(n2w 0)end.
Definition inc_i:=match after_item with Seq _ (Assign Local _ e)=>e|_=>panLang.Const(n2w 0)end.
Definition erase_args:=[RField 1(Var Local(strlit "s"))]:list(exp 64).
Lemma clear_at_row s q x args b ls rt:del<>n2w 0 -> reached receipt_prefix caller deletion_row s -> in_scan s ->
lreach deletion_row s q x -> calls_here q(settlement_name true)args -> QJ.entry_call x(settlement_name true)args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Nz At (Inv & Live) Lex Here En.
change deletion_row with (DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")item_args after_item)in At,Lex.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Lex)as[(-> & _)|(body & ls0 & rt0 & val & z & Enter & Run & Sh & Ty & Rest)].
{ destruct Here as(Bad & _);discriminate Bad. }
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ body ls0 rt0 val z Nz At Inv Enter Run)as Row.
pose proof(item_live _ s body ls0 rt0 val z At Live Enter Run)as Lv.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Run Sh Ty))as Nx.
change after_item with (Seq(If has_item (panLang.Call(Some(None,None))(settlement_name true)erase_args)panLang.Skip)(Assign Local(strlit "i")inc_i))in Nx,Rest.
destruct(QavG.lreach_seq _ _ _ _ _ _ _ Rest Here)as[If0|(y & _ & Ass)].
2:{ pose proof(lreach_leaf (Assign Local(strlit "i")inc_i) y q x (fun r w H=>ltac:(inversion H))Ass)as E;subst q;contradiction. }
destruct(lreach_if _ _ _ _ _ _ If0)as[(-> & _)|(g & G & Arm)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ Nx(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ G))as Ab.
destruct(negb(bool_decide(g=n2w 0)))eqn:Test.
2:{ pose proof(lreach_leaf panLang.Skip _ q x (fun r w H=>ltac:(inversion H))Arm)as E;subst q;contradiction. }
destruct(lreach_plain2 _ _ _ _ _ _ Arm)as(-> & ->).
destruct Here as(_ & <-).
exact(proj1(clear_both (panLang.Call(Some(None,None))(settlement_name true)erase_args) _ (settlement_name true) erase_args b ls rt eq_refl (conj eq_refl eq_refl) Ab Row Lv En)).
Qed.
Theorem scan_price (Older:forall b len,W b len -> w2n b+len<=w2n tx) (Live:L caller)
q x args b ls rt:lreach message_continuation caller q x -> calls_here q(settlement_name true)args ->
QJ.entry_call x(settlement_name true)args b ls rt -> cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Lex Here En.
destruct(clear_origin caller x q args Lex Here)as(u & At & Visit).
destruct(region_origin caller u Mc At)as(w & v & Path & Read & _ & -> & g & Guard & On).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Aw;pose proof(path_mapped _ _ _ _ Mc Aw)as Mw.
destruct(scan_reached O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Storage P Ends w Aw)as(C & Out).
pose proof Storage as(_ & _ & _ & _ & (Oc & Od & Sd & Rows) & _).
pose proof(proj2(proj2(proj1 C)))as Sy.
assert(V:v=ValWord del).
{ refine(loaded_word w _ v(out+n2w 24)%w del Read _ _).
- unfold has_word in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst v.
assert(Dl:has_word(set_var(strlit "del")(ValWord del)w)(strlit "del")del)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Nz:del<>n2w 0).
{ intro E;apply On;unfold scan_guard in Guard;cbn[eval]in Guard;unfold has_word in Dl;rewrite Dl,E in Guard.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Guard;injection Guard as <-;reflexivity. }
set(c:=set_var(strlit "del")(ValWord del)w)in *.
assert(Ic:in_scan c).
{ split.
- split;[split;[exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))|exact(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0))]|exact Dl].
- refine(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High w c eq_refl eq_refl eq_refl _).
exact(live_at_scan O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller D U Pairs Root World be0 rcs skey fee j (proj1(proj2(proj2 Storage)))
(early_free O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)
(fun a len H=>Older a len(or_introl H))(proj1 Storage) raw rd stb sd rn rc sn sc out del w Storage Older P Live Aw). }
rewrite scan_shape in Aw.
pose proof(reached_child _ _ _ _ _ _ Aw(dec_run(strlit "del")One deleted_read(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Ac.
pose proof(reached_child _ _ _ _ _ _ Ac(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ Guard))as Ab.
destruct(bool_decide(g=n2w 0))eqn:G;[apply bool_decide_spec in G;contradiction|].
change(reached receipt_prefix caller scan_body c)in Ab.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k [strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->in_scan s ->in_scan t).
{ intros s t H M Be Lo (Is & Ls);split.
- exact(scan_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del s t H M Be Lo Is).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t H M Be Ls). }
destruct(clear_loop_site caller in_scan Same (fun s t=>step_live deletion_row s t Nz eq_refl)c q x args Ab Ic Visit Here)as(z & Az & Iz & Row).
exact(clear_at_row z q x args b ls rt Nz Az Iz Row Here En).
Qed.
End Clear.
End QcKN.

Module QcKO.
Import QaoU QaGE QQ3 Qgk Qak5.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QkH Qjw Qasf QatB QUj QacD Qavz Qavy Qvb QRO QiY QxP Qc1 QT4 QE7 QfE Qas QT Qyj QU Qal6 Qap QaT Qak QHp QQ QcP Qtl Qp3 Qab Qai QJ Qc9 Qac Qag Qaqk QarX QuX Qrl QEF Qpa Qaa QN Qam Qha QG Qaz.
Import QaEx Qik Qah Qbb QjK QcJ Qcc QhX Qhc Qvw Qbr QaV Qaf.
Open Scope N_scope.
Import QFN QxE Qar.
Import QJ QFA QF4 QeM QdM Qaou Q3E Qarx QKy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL QajH QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbK Qae.
Import QN.

Import QLr QaM.
Import QU QZ Qeg Qav3 Qar1 QaPL Qata.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Q49 Qbmu QbaF QbjO Q0d Q3b Qa5 Qc9 QiT.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbKo QaRd Qbo1 Qbo0 Qa6v Q5G.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Import Q70 Q7P Qb74 QbPc QbKq QbKp QWi QV2 Qa7 QadR Qaao QaaF QbFP Qbmv Q2H.
Import lemmas.

Import Qan Q9e QbT Qap QJK Qag.
Import Qav.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list (stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start message_continuation caller.
Hypothesis Work:witness_cache_after_workspaces start ws.
Variables (be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv (u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached receipt_prefix caller q x ->lreach message_continuation caller q x ->CreditInv x ->
calls_here q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\at_prefix start caller credit en /\mapped en /\amount_shaped en /\
exists key,has_word en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex (Inv & Live) Here Good En u.
destruct(Q70.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x (strlit "create_ether") args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex))Here En)as At.
pose proof(path_code _ _ (proj1 mapped0) _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex)))as C.
destruct(settlement_shape input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma credit_first (x y:S):reached receipt_prefix caller sender_credit x ->lreach message_continuation caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QJK.sender_operand;credit_amount "gra"]).
destruct(plain_call_exit (strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:calls_here sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout (proj1 Work) start caller mapped0 (declaration_base _ _ _ D) Rc Scratch
(fun u a rv w R Qu Au Ku E=>packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E (N.le_0_l _) Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x (strlit "create_ether") args credit ls rt v t eq_refl Here A (proj1 Inv) En Ev).
- pose proof(paid_return create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High credit_returns_commit input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach message_continuation caller q x ->
calls_here q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc (I & J);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args (path_code _ _ (proj1 mapped0) _ _ Rc)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live) Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx.
Import QaGb.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Import words.
Import Qhb Qa2v.
Import Qbms Qbmt QaSe QbfO Qa7G Qcn.
Import finite_map.
Import Q2H QaQ Qbcg Qbmp Qa5 QU.
Import QbUH Qa3y QaHC Qqz QY Qac.
Import words.

Import Qchx Qaqq Qb0Q Qa6.
Import QcsX Qb0R.
Import Qaws QcKN Qbmv Qchw QbFP QcsU QauI QatH.
Definition ready_work clear:=covered_starts(fun _ _ s0 k=>
forall caller,reached QG.entry_call (set_clock k s0)message_continuation caller ->
settlement_ready(set_clock k s0)caller ->
forall q x args b ls rt,lreach message_continuation caller q x ->
calls_here q(settlement_name clear)args ->QJ.entry_call x(settlement_name clear)args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x))).
Theorem clear_ready_work:ready_work true.
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & Facts) caller Rc
(out & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & outer & src & Addr &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out0 & del &
Work & Layout & Storage & Q & _ & Older) & Top & Own & Live) q x args b ls rt Lex Here En.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
pose proof(proj2(proj1 Layout))as High.
exact(scan_price O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out0 del
input ctxt s0 k caller D M B Rc U P Work Layout Storage Q (w2n out+96) outer src
ltac:(lia) ltac:(lia) Older Live q x args b ls rt Lex Here En).
Qed.

Theorem live_writer:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) tx_body en ->
forall q e args b ls rt,lreach tx_body en q e ->calls_here q(settlement_name true)args ->
QJ.entry_call e(settlement_name true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(covered_map _ _ _ (covered_both _ _ joint_returns(covered_more 13 _ clear_ready_work))).
intros input ctxt s0 k (Joint & W) en R q e args b ls rt L H E.
destruct(settlement_origin true en e q args L H)as(site & body & ps & sh & val & u & Path & Call & Run & Sh & Shape & Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)message_continuation caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W (more_clock 13 caller)(more_reached 13 _ _ _ _ Rc)(raise_ready _ _ (Joint caller Rc))
q (raised 13 e)args b ls rt(lreach_more 13 _ _ _ _ Tail)H(raised_call 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs & _ & _ & Tick);rewrite(raised_entry 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step (raised 13 y)(raised_reached 13 _ _ _ _ Ry)r(raised 13 t)n(raised_run 13 _ _ _ _ Ev N)N _).
rewrite raised_work;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End QcKO.

Module Qc8R.
Import QaoU QaGE QQ3 Qgk Qak5.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QkH Qjw Qasf QatB QUj QacD Qavz Qavy Qvb QRO QiY QxP Qc1 QT4 QE7 QfE Qas QT Qyj QU Qal6 Qap QaT Qak QHp QQ QcP Qtl Qp3 Qab Qai QJ Qc9 Qac Qag Qaqk QarX QuX Qrl QEF Qpa Qaa QN Qam Qha QG Qaz.
Import QaEx Qik Qah Qbb QjK QcJ Qcc QhX Qhc Qvw Qbr QaV Qaf.
Open Scope N_scope.
Import QFN QxE Qar.
Import QJ QFA QF4 QeM QdM Qaou Q3E Qarx QKy.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QaL QajH QQ Qat Qab Qfn Qac Qaf QJ Qbx Qaa Qad Qbk Qao Qau QbK Qae.
Import QN.

Import QLr QaM.
Import QU QZ Qeg Qav3 Qar1 QaPL Qata.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
 
Import Q49 Qbmu QbaF QbjO Q0d Q3b Qa5 Qc9 QiT.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbKo QaRd Qbo1 Qbo0 Qa6v Q5G.
Local Abbreviation credit:=(function_body guestFn_create_ether).
Local Abbreviation erase:=(function_body guestFn_clear_account_preserving_balance).
Import Q70 Q7P Qb74 QbPc QbKq QbKp QWi QV2 Qa7 QadR Qaao QaaF QbFP Qbmv Q2H.
Import lemmas.

Import Qan Q9e QbT Qap QJK Qag.
Import Qav.
Section Charges.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(settlement_live bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(block_key_address bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list (stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start message_continuation caller.
Hypothesis Work:witness_cache_after_workspaces start ws.
Variables (be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv (u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached receipt_prefix caller q x ->lreach message_continuation caller q x ->CreditInv x ->
calls_here q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\at_prefix start caller credit en /\mapped en /\amount_shaped en /\
exists key,has_word en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex (Inv & Live) Here Good En u.
destruct(Q70.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x (strlit "create_ether") args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex))Here En)as At.
pose proof(path_code _ _ (proj1 mapped0) _ _ (reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Lex)))as C.
destruct(settlement_shape input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma credit_first (x y:S):reached receipt_prefix caller sender_credit x ->lreach message_continuation caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QJK.sender_operand;credit_amount "gra"]).
destruct(plain_call_exit (strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:calls_here sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout (proj1 Work) start caller mapped0 (declaration_base _ _ _ D) Rc Scratch
(fun u a rv w R Qu Au Ku E=>packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E (N.le_0_l _) Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x (strlit "create_ether") args credit ls rt v t eq_refl Here A (proj1 Inv) En Ev).
- pose proof(paid_return create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High credit_returns_commit input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t (set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach message_continuation caller q x ->
calls_here q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc (I & J);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args (path_code _ _ (proj1 mapped0) _ _ Rc)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live) Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QeP Qdg Qai Qo0 Qao QHL QGN QuB QrI QrO QaO Qdx QBb QMc Qzv Qwr Qh8.
Import Qx3 Qq6 Qrg Qvt QEz QBM QX5 QVE QZQ QOX QRY Q0I QXI QVO.
Import Q7Q Qadi Qabq.
Open Scope N_scope.
Import Qhu QlO Qai Qdx.
Import QaGb.
Import QaQo QaQp QaM5 QaQq Qawr QapE QaGM QaV Qcl QbY Qbr QHa QahA Qatb Qaf QbZ QbB.
Import QaSb QaSc QwB Qar0 Qac QGi QbN Qfz QQ.
Import QaUn QaS7 QaSd QaS8 QaPx QaMZ QaqH QQ6 QbX Qgn Qab Qa7 QpU QaBZ Qbb Qan.
Import QKy Qax QdM Qt4 QC1.
Import Qbf QbF Qakl Qac0 QaS9 Qa1f.
Import words.
Import Qhb Qa2v.
Import Qbms Qbmt QaSe QbfO Qa7G Qcn.
Import finite_map.
Import Q2H QaQ Qbcg Qbmp Qa5 QU.
Import QbUH Qa3y QaHC Qqz QY Qac.
Import words.

Import Qchx Qaqq Qb0Q Qa6.
Import QcsX Qb0R.
Import Qaws QcKN Qbmv Qchw QbFP QcsU QauI QatH.

Import QcKO Q8p Qaou Qc8.
Definition erase_mark(p:prog 64):=same_digest p(function_body guestFn_clear_account_preserving_balance).
Definition erase_free (f:mlstring):=negb(named (List.map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"]) f).
Definition pre_erase (f:mlstring):=negb(bool_decide(f=settlement_name true)).
Example via_tx:forallb(through_entry [strlit "process_transaction"] erase_mark pre_erase)(functions guestAst)=true /\
excludes_site erase_mark pre_erase QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(excluded_entry erase_mark erase_free)(functions guestAst)=true /\
forallb(fun q=>negb(erase_mark q))(Qc8.subs tx_body)=true /\
forallb(fun f=>erase_free f ||bool_decide(f=settlement_name true))(Qc8.callees tx_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem live_clears:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call (set_clock k s0) (function_body guestFn_clear_account_preserving_balance) e ->cheap_destroys (function_body guestFn_clear_account_preserving_balance) e).
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_facts live_writer)).
intros input ctxt s0 k (Facts & Work) e Path.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
assert(Mark:erase_mark(function_body guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(through_calls [strlit "process_transaction"] erase_mark pre_erase (proj1 via_tx) _ _ _ _ (proj1 M) (proj2 via_tx) Path Mark)
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QdM.entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn [existsb] in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QaqH.named_body x _ args b ls rt tx_body Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed & No & Calls).
destruct(first_called_scope _ _ _ _ Inside)as[L|(a & z & g & xs & p & ys & sh & L & H & Ent & Rest)].
- pose proof(proj1(forallb_forall _ _)No _ (Qc8.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _ (calls_callees _ _ _ _ (Qc8.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+ pose proof(lreach_code _ (set_locals ls(dec_clock x)) _ _ (proj1 Mx)L)as C.
pose proof(excluded_body _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(excluded_reach _ _ Closed p (set_locals ys(dec_clock z)) _ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+ apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u (reached_trans _ _ _ _ _ _ Rest R)).
Qed.
End Qc8R.

Module QdOh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QaF QaN QNB Qaf Qan Qay QgT.

Import QbUB QbjL Qb0T QaYr QboV Qaqq.
Import QRA Qvt Qx3 Qq6 Qrg Qt4 QC1 QBM QKe QaUk Qbm Qwr Qba QaM QaV QbY Qbc QU QaKV QaRc Qxa QgH Q61 Qvr QXj QOY Qab.

Import Qchy Qcs3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QbuS QaYy.

Import Qc8R QaxA Qaws QUS Qxh QYr.
Import ListNotations.
Local Abbreviation Erase:=(function_body guestFn_clear_account_preserving_balance).
Local Abbreviation Commit:=(function_body guestFn_modify_state_commit).
Definition ds:=((strlit "destroy_storage",marked_price)::message_list).
Local Abbreviation Destroy:=(function_body guestFn_destroy_account).
Definition dp:N:=Eval vm_compute in match counted_quote (full_over ds) 2 Destroy with Some n=>n|None=>0 end.
Definition ads:=((strlit "destroy_account",dp)::ds).
Definition cp:N:=Eval vm_compute in match counted_quote (full_over ads) 2 Commit with Some n=>n|None=>0 end.
Definition cs:=((strlit "modify_state_commit",cp)::ads).
Definition ep:N:=Eval vm_compute in match counted_quote (full_over cs) 2 Erase with Some n=>n|None=>0 end.
Definition es:=((strlit "clear_account_preserving_balance",ep)::message_list).
Definition live_row:N:=Eval vm_compute in match marked_quote [] (full_over es) deletion_row with Some n=>n|None=>0 end.
Print cp. Print ep. Print live_row.
Lemma live_row_ok {F} root (start:state 64 F):
List.Forall (given_on root start) message_list ->
(forall e,reached root start Erase e ->cheap_destroys Erase e) ->
reached_budget root start deletion_row live_row.
Proof.
intros L A.
assert(E:reached_budget root start Erase ep).
{ intros s r t k At M Ev Nt W.
assert(S:List.Forall (given_on Erase s) message_list).
{ rewrite List.Forall_forall;intros x I ps p sh Decl u o v h R.
exact(proj1(List.Forall_forall _ _) L x I ps p sh Decl u o v h (reached_trans _ _ _ _ _ _ At R)). }
assert(D:List.Forall (given_on Erase s) ds).
{ constructor;[|exact S]. refine(given_one _ _ "destroy_storage" destroy_program marked_price _ _).
- vm_compute;reflexivity.
- intros u o v h R _;exact(A s At u R o v h). }
assert(B:List.Forall (given_on Erase s) ads).
{ constructor;[|exact D]. refine(given_one _ _ "destroy_account" Destroy dp _ _).
- vm_compute;reflexivity.
- refine(reached_counted_quote _ _ _ 2 (full_over_ok _ _ _ D) _ _ _);vm_compute;reflexivity. }
assert(C:List.Forall (given_on Erase s) cs).
{ constructor;[|exact B]. refine(given_one _ _ "modify_state_commit" Commit cp _ _).
- vm_compute;reflexivity.
- refine(reached_counted_quote _ _ _ 2 (full_over_ok _ _ _ B) _ _ _);vm_compute;reflexivity. }
refine(reached_counted_quote _ _ _ 2 (full_over_ok _ _ _ C) Erase ep _ s r t k (reached_root _ _) M Ev Nt W);vm_compute;reflexivity. }
assert(G:List.Forall (given_on root start) es).
{ constructor;[|exact L]. refine(given_one _ _ "clear_account_preserving_balance" Erase ep _ E);vm_compute;reflexivity. }
refine(marked_quote_ok root start [] _ (full_over_ok _ _ _ G) (List.Forall_nil _) _ _ _);vm_compute;reflexivity.
Qed.
End QdOh.

Module QcKP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QN QT Qg3 QG QQ QJ Qaa Qak Qav QaF QaN QNB Qaf Qan Qay QgT.

Import QbUB QbjL Qb0T QaYr QboV Qaqq.
Import QRA Qvt Qx3 Qq6 Qrg Qt4 QC1 QBM QKe QaUk Qbm Qwr Qba QaM QaV QbY Qbc QU QaKV QaRc Qxa QgH Q61 Qvr QXj QOY Qab.

Import Qchy Qcs3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst source_work.

Import QbuS QaYy.
Import QdOe QdOh Qc8R.
Definition band_tx_rate:N:=450000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan (below (strlit "i") del_exp) deletion_row (empty_row item_price) live_row deletion_rows_limit.
Lemma del_paid_is:paid_scan (below (strlit "i") del_exp) deletion_row (empty_row item_price) live_row deletion_rows_limit=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>returns_paid band_tx_rate QG.entry_call (set_clock k s0) QaYr.del_loop del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>deletion_bound (set_clock k s0) deletion_rows_limit)) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _ (covered_lists A B) (covered_both _ _ Dels live_clears)))).
intros input ctxt s0 k (Facts & (L & _) & Count & Live);unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(full_over_ok QG.entry_call (set_clock k s0) message_list L)as E.
rewrite <-del_paid_is;refine(del_loop_paid _ M band_tx_rate item_price live_row deletion_rows_limit _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps & rt & D);exact(E _ ps item_program rt item_price D item_price_is).
- exact(live_row_ok _ _ L Live).
Qed.
End QcKP.

Module Qb8R.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.
Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QaqL QdV QY.
Import Qwr QRB QCk QBX QAO QAb.
Import Q0T Qfz.
Import QOY QeU QdT QaP Qf2 QJ Qaa Qje QaF QbW Qay QaM QiV QbA QbP Qho QVF Q1s Qae Qat Qiw QXj Qabp.
Import Qah Qxa Qsb Qcf QcC Qcv QbR Qax QgR.
Import Classical.
Import Q0o QLI Qgw QUT Qzq QDj Qzv Qalb QaIE QasJ QaNV QaL QcF QaD QaC QaLO Qh8 QHa QSF QahA QamJ QSU Qvr.
Import Qab Qa3D QaM3.
Open Scope N_scope.
Import QaW6 Qa6u QbZ QbB QaZO.
Import HostMemory.
Import Qx3 Qq6 Qrg Qvt QBM QVE QatH Qt4 QC1 Q6H.

Import Qac Qq6 Qrg Qt4 QVO Qao Qaf QaBL Qbmr QbfN QbjN.
Open Scope N_scope.
Import Qa4Z QbCe Qaht Qxa.
Import QbjS QbaH Qbyz QbKG Qb8H QbKH.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Definition fixed_builder:N:=Eval vm_compute in builder_paid_price scan_base.
Lemma builder_add d:builder_paid_price(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(builder_paid_price scan_base);unfold builder_paid_price.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid builder_rate tx_body sys(function_body guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_accounts covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) (covered_both _ _ economical_rate covered_row)))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at builder_rate s builder_program (fixed_builder+scan_byte*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_delta builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(rate_at witness_rate builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(paid_inside _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(reached_trans _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 


End Facts.
Print fixed_builder.
Print scan_base.
End Qb8R.

Module QcKQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
 
Theorem allocated_slot_limit {F}(s u:state 64 F) keys n:
has_word s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->
mapped s ->heap_ptr_at s keys ->2701132496<=w2n keys ->w2n keys<=w2n heap_limit ->
child_run after_listed_rows s key_allocation_tail u ->w2n n<=4839567.
Proof.
intros Nk Small M H Bottom Fit Edge.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u key_to_fields_route (proj1 M) Edge) as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
cbn [extra.OPT_MMAP] in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b) as[x|] eqn:V;[|discriminate A].
injection A as <-.
destruct(addition_inputs _ _ _ _ V) as(p & r & Prod & Eight & ->).
cbn [eval] in Eight;injection Eight as <-.
cbn [eval extra.OPT_MMAP] in Prod;rewrite Nk in Prod;injection Prod as <-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite <-(n2w_w2n n) at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st z _ ret (proj1 M) eq_refl Call) as(h & Ptr & Space & Lim & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite Bytes in Space;change(w2n heap_limit)with 2952790016 in Lim;lia.
Qed.
End QcKQ.

Module Qc8S.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.
Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QbG.
Import Q5h Qzr.
Import Q2O QpH.

Import QalD Qann Q7y QagM.
Import Qan7 Qagf Qau.
Import Qano Qanp QamN Qah2 Qal5.
Import QfO QRL QJv QKu.
Import QbV.
Import QYG QamZ QaaC Qn0 Qka QKv QGW.
Import QiX Q8P Q9b.
Import Qdx.
Import QaaS.
Import Q5z QfZ Qbr QaV Qkz QTJ.
Import Q8O Qaiz Q26 QLS Qah QfE Qbb QH9 Q7c QGp.
Import QaeY Qahi QdJ QjX Qlf Qcb Q8u.
Import QMp.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QkJ Qac QIj QRd QG3.
Import Ql9 QhZ QM5 QbN Qas QdK QaL QeC Qa5 Qjr Qbx Qat Q0K Qcy Qbi QaA QaY QbB.
Import Parameters.
Import QH5 QdK QbN Qas QG QN QT QJ Qaf QQ Qab Qaa QaY QbQ Qad.

Import Qahl QGp.
Import Qao Ql9 QbX QcB QaA Qau QcA Qai.
Import Q7y QaeL Qaf6 Qdx.
Import Qamy QamO.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Example environment_path_slots:
first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding /\
spine_slot environment_mark(strlit "tx")(transaction_after_fresh false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem decoded_environment_floor input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall init,reached QG.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached QG.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached QG.entry_call start tx_body en ->
evaluate(QcB.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
environment_receipt_gap e bs pl rows n bo arr /\block_receipt_rows e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(block_key_address bs)+52<=w2n a ->memory e a=memory en a) /\
environment_recipient_seed e /\exists decoded ts,has_word en(strlit "tx")decoded /\has_word e(strlit "tx")decoded /\
heap_ptr_at en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(located_keys e decoded(fun key=>w2n sponge_frontier<=w2n key) /\decoded_key_band e decoded ts) /\2701132496<=w2n decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path (proj1 environment_path_slots))as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia) Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Q8O.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(price_environment_region input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia) Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=receipt_region_size bo arr) ->
sender_regions(receipt_decoded_regions bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:active_receipt_gap e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout) hh Ph b0 len (Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout) hh old fresh Ph Bl Tr Gr item I b0 len x l (Range _ _ Own) Sg). }
split;[exact(environment_receipt_gap_intro e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(active_gap_block_rows e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo (receipt_region_size bo arr) a (Range _ _ (conj eq_refl eq_refl))
ltac:(unfold contained_word,receipt_region_size;lia) Lo After).
apply PriceWords;lia. }
unfold heap_ptr_at in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:has_word e(strlit "tx")decoded).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path (proj2 environment_path_slots)).
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded (w2n hp-w2n decoded) a (or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold contained_word;lia) ltac:(lia) ltac:(lia))(PriceWords a ltac:(lia) ltac:(right;lia) Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold gas_cell;rewrite Keep;[exact Rc| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(environment_allocation_arenas start e lower M B U P (reached_trans _ _ _ _ _ _ Rm (cut_path_reaches _ _ _ _ _ Path)) Time)
as(next & ef & esp & Ep & Eo).
unfold heap_ptr_at in H;rewrite(proj1 Ep)in H;injection H as <-.
split;[|change(2701132496<=w2n bs)in Sponge;lia].
exact(relocated_decoder_keys en e decoded hp next ef esp _ (process_access_row_keys start en lower decoded M At Te Input Named)
(proj1 Ap) Ep Eo ltac:(lia) Keep).
Qed.
End Qc8S.

Module QcKR.
Import QNz.
Import QHW.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaA QasY QasB Qasg Qarl Qc4 QQV Qb0 Q9a Qb3 QT Qah QU QabC QbX QcR Qav QGq QFy QnM Qru Qap QFj Qak QaO QsV QdN Qbb Qcb Qash QQ QXv QHt Qn0 Qab Qai Qaf QJ Qni Qac Qoo QTJ Qaa QN QG Qaz Qbv Qaca Q7z QMU Qao Qkm.
Import Q37 QPE Q5i QKq Qagp.
Import QZL QDv Qai2 Qdx Qm7 Qajh QY QhZ QIb Qa5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import QvC QPv QalR QamB Qew.
Import QTo Qdx.
Import Qzp.
Import Q1z QaML QaMK QamO Q8d QSz Q8N.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import Qc8S QaW4.
Import Qbk QIa QO7 QOn Qbn QoJ Qd5 QxB QIt Qyk Qaw QiT QaRR QaDh QyS QDv QaG Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QCx QVL QYl Qqh QLa QV8 QaW ProtectedGlobal QcW Qav QWm Qby QWT QfF Qbg QbI QT QaO QKu Qag Qog QWJ Ql4 QYF QXR QaL Qkc Ql9 Qay Qat Qao QwV QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl QZB QZC QGp QhZ QnM Qdr Qms Q0O QRL QY8 QVM QMp Q0y Qbu QYG QO6 Qey Q1a QGZ QbP Qjr QaY Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG Q5h Q7c Qcy Q2O QpH Q5z QfZ QTJ QbX Qa5 Q8O Qaiz Q26 QLS Qah QfE Qbb QcB Qahl QaKO Qlf Qcb QaLp Qs9 Qbi QeC QBm QCB Qev QcR Qb0 Qka QMM Qhx QaAf QaFt QaC4 QaHn QauT QaKd Qagf Qamy Qn0 Q8P QamN QGW QkJ Qb3 Qal5 QFj QaPh QaNx QaOq Qdx QI2 Qrq QKh QM8 Qoo QyQ QaSO QaTY QFy Qru QsV Qals QLq QgP QMT QbS QbZ Qay0 QaOp QaMM QaTZ QaUU QbB QKZ Q1f QIm QhK QaE3 QaNy Qt8 QaOl QaAe Qda QMF QIb QLR QMU QeG QaQY QaP9 Qapz QaL3 Q7y QagV Qfy Qob QaRG Qan QaK QaE QaRH QaHb QmF QamZ QaaC QM5 QiX Q9b QaaS QJF QRd Qc4 Q08 QrY QEN QlE QdC QcA Qau Qbx QdX QaGV QpB Qco Qdu Qj3 QazU Qhy Qnm Qdn Qrj QeS Qfl Qhn QaX QwN QaH Qeh Qfd Qcs Qe3 Qb4 QkB Qaj Qfs QeF QfY QfM Qdz Qcd Qd8 Qem Qch QcN QaP QcK Qck Qbv Qe7 Qbm QbJ QeD Qa1 QeA Qfb QdY Qbq QbR QcG QdH Qbw QcH Qbc Qdi QdO Qb9 QdB QdU Qdc QcL QeL QdW Qez Qfg Qdb Qfj Qcp QfU Qfp QfQ QfG Qfh Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 Qgb Qgd Qf7 Qge Qcf Qgs Qgp Qgq Qfr Qej Qgt Qgj Qc0 Qf0 Qgv Qgl QfR QfK QfL Qgy Qf9 Qfw QgJ QgA Qgm QgG QfV QgI QgL QgB Qd1 QeI Qgx QdN Qd3 QdE QAe Qei QgC QaEU QaRQ QaeY Qahi QdJ QjX Q8u Qcj QpU QtE QIj QG3 Q0K QH5 QbQ Qaf6 QaeL QamO QaT0 QalD Qann QagM Qan7 Qano Qanp Qwl QaCY QaFV Qgr QXa QZo QZn QTA QaQX QaQQ QaP1 QaP0 QIT QAK QaMG Qdv QaP8 QiE QgY Qba QaMK QaLq QlW Qbo QaT1 QaML QEw QaN QaF QaiS QXv QbA QJT QaiH.
Import Qai2 QaOo Qax QKv Qkz Qa0 QaV QbH Qni Quh Qkm QS6 QH9 Qbr QcI Q9X QvP Qzr QaIO QTY Qah2 QUo QU5 QBl QaBY QlO.
Definition decoded_count {F}(u:state 64 F) := exists m,
has_word u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64 /\
(0<m ->exists tx,2701132496<=w2n tx /\located_widths u tx /\gas_cell u tx 216=panSem.Word(n2w m)).
Theorem decoded_count_at input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(cut+1) ->saved_pair_words QG.entry_call start(cut+1) ->
later_system_returns start(cut+1) ->later_transaction_returns start(cut+1) ->timed_package_residuals64 start(cut+1) ->
reached QG.entry_call start address_array_allocation u ->cut+1<=clock u ->heap_ptr_at u array ->decoded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(array_site_origin start u M Ru)as(en & mid & e & Ren & Fresh & Way & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(transaction_entry_state input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b & bo & arr & pl & rows & n & bs & ws & Rb & Pl & _ & _ & Places & Sponge & Cat & St).
pose proof Places as(b2 & _ & _ & _ & _ & Sw & Low & _ & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(reached_transaction_history_path start en M Ren)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(systems_before_loop start init0 M Seen)as(b3 & At & ToLoop).
pose proof(unique_beacon_call_state start b b3(proj1 M)Rb At)as <-.
pose proof(path_clock_bound _ _ _ _ ToEn).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist & Gap & Span).
pose proof St as(((Cat2 & _) & _) & _).
destruct(guarded_transaction_loop input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _);exact N) Hist Gap)
as(Init & Body & Mb & Seed & Sp & BsBo & BoArr & KeyEnd & (KW & RetAt) & Bs88 & BeforeKey & KeyBound & Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(decoded_environment_floor input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia)) Input Ren Fresh Way ltac:(lia) Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_ & _ & _ & _ & tx & ts & Name & Ne & H & _ & Keep & (Keys & Band) & Floor).
assert(Re:reached QG.entry_call start environment_allocation e).
{ eapply reached_trans;[exact Ren|rewrite tx_body_split;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(allocation_listed_rows start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia) Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu & Ku & m & Nal & Size & Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx;exact(conj Floor(conj (proj1 Ku) Field)).
Qed.
End QcKR.

Module QcKS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.

Import QTA QaCY.
Lemma decoded_rows_fit {F}(s:state 64 F) tx hp n:
2701132496<=w2n tx -> located_widths s tx ->
gas_cell s tx 216=panSem.Word(n2w n) -> heap_ptr_at s hp ->
w2n hp+(n+1)*8<=2952790016 -> n<=7864300.
Proof.
intros Low (p & c & ws & _ & H & _ & _ & _ & (a & f & sp & (A & _) & _ & _ & Top) & Bot) N Hptr Fit.
unfold heap_ptr_at in Hptr;rewrite Hptr in A;injection A as <-.
rewrite N in H;injection H as <-.
destruct(N.le_gt_cases n 7864300)as[Yes|No];[exact Yes|].
assert(V:w2n(@n2w 64 n)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
rewrite V in Top,Bot.
pose proof(Top(n2w 0)ltac:(change(0<n);lia))as BaseP.
specialize(Bot(n2w 0)ltac:(change(0<n);lia)).
specialize(Top(n2w 7864300)ltac:(change(7864300<n);lia)).
unfold row_field in Bot,Top,BaseP.
rewrite <-(n2w_w2n p),word_mul_n2w,!word_add_n2w,w2n_n2w in Bot,Top,BaseP.
change(2701132496<=w2n tx)in Low.
change(w2n tx+400<=(w2n p+16) mod 18446744073709551616)in Bot.
pose proof(w2n_lt p)as L;change(w2n p<18446744073709551616)in L.
assert(B:w2n p+16<18446744073709551616).
{ destruct(N.lt_ge_cases (w2n p+16) 18446744073709551616);[assumption|].
rewrite N.mod_eq in Bot by discriminate.
pose proof(N.div_le_lower_bound (w2n p+16) 18446744073709551616 1 ltac:(discriminate) ltac:(lia));lia. }
rewrite N.mod_small in Bot by exact B.
change((w2n p+16) mod 18446744073709551616+8<=w2n hp)in BaseP;rewrite N.mod_small in BaseP by exact B.
change((w2n p+188743216) mod 18446744073709551616+8<=w2n hp) in Top.
destruct(N.lt_ge_cases (w2n p+188743216) 18446744073709551616).
- rewrite N.mod_small in Top by assumption;lia.
- lia.
Qed.
End QcKS.

Module Qc8T.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import QTA Qb1T Q58.
Lemma returned_floor_tokens {F} (s t:state 64 F) ret n r ws:
has_word s nkey n ->has_word s recipient r ->has_word s tokens_key(n2w(list_tokens ws)) ->
evaluate(floor_suffix,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+list_tokens ws)*16+(12000+w2n r)))].
Proof.
intros Nn R Tok E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & A & B & _).
cbn [eval OPT_MMAP] in A;change(eval s (loc "data_n")=Some(ValWord n)) in Nn.
change(FLOOKUP(locals s)(strlit "data_n")=Some(ValWord n)) in Nn;rewrite Nn in A;injection A as <-.
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & C & D & _).
cbn [eval OPT_MMAP set_var set_locals locals] in C;rewrite !FLOOKUP_UPDATE in C.
unfold has_word,tokens_key in Tok;rewrite Tok in C;injection C as <-.
lazymatch type of D with evaluate(_,?st)=_=>set(base:=st) in * end.
assert(Rec:has_word base recipient r) by (unfold base,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact R).
assert(Total:has_word base (strlit "total_floor_tokens") ((n*n2w 4)+n2w(list_tokens ws))%w).
{ unfold base,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof(intrinsic_base_return base z ret r _ Rec Total D) as H.
destruct H as (v & ->);exists v;f_equal.
rewrite <-(n2w_w2n n) at 1;rewrite <-(n2w_w2n r) at 1.
repeat rewrite (proj1 WORD_ADD_0);repeat first [rewrite word_mul_n2w|rewrite word_add_n2w].
replace (w2n n*4) with (4*w2n n) by lia;reflexivity.
Qed.

Lemma legacy_access_tokens {F} (s t charge:state 64 F) ret:
eval s(tx_field 0)=Some(ValWord(n2w 0)) ->
evaluate(recipient_tail,s)=(Some(panSem.Return ret),t) ->
caller_path fee_mark auth_path charge recipient_tail s ->
has_word charge tokens_key(n2w 0).
Proof.
intros Tag E Path;rewrite access_segment_shape in E,Path.
destruct(returned_decl _ _ _ _ _ _ _ E) as (a & end_ & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A) as (b & z & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Fields:forall off,eval start(tx_field off)=eval s(tx_field off)).
{ apply same_tx_fields;[unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(SkipBranch:evaluate(If table_test table_arm Skip,start)=(None,start)).
{ rewrite evaluate_eqn;cbn [evaluate_body table_test eval];fold(eval start(tx_field 0));rewrite Fields,Tag.
change(evaluate(Skip,start)=(None,start));rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate,SkipBranch in B.
destruct(returning_sequence apply_tokens _ _ _ _ eq_refl B) as (after & Pay & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & final & [= <-] & End & _).
lazymatch type of End with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Enter:caller_path fee_mark auth_path entry
(Dec access_key One (Const(n2w 0))(Dec tokens_key One (Const(n2w 0))
(Seq(If table_test table_arm Skip)(Seq apply_tokens authorization_decl)))) s).
{ unfold start in *;unfold entry;eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact SkipBranch|];eapply after_seq;[reflexivity|exact Pay|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity. }
rewrite <-(caller_mark_unique _ _ _ _ _ Enter _ Path).
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(locals after)tokens_key=Some(ValWord(n2w 0))).
rewrite(QaM.framed_sound tokens_key apply_tokens eq_refl _ _ _ Pay Logic.I).
unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem intrinsic_floor_receipt {F} (s t:state 64 F) ret:
mapped s ->evaluate(intrinsic_body,s)=(Some(panSem.Return ret),t) ->
exists ws n r v,table_receipt s ws /\ (eval s(tx_field 0)=Some(ValWord(n2w 0)) -> ws=[]) /\ n<=window_budget 1 /\r<=12000 /\
ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*n+list_tokens ws)*16+(12000+r)))].
Proof.
intros M E;destruct(calldata_recipient_segment _ _ _ M E) as (a & z & n & d & r & i & R & Seg & TxA & Ma & Prices).
destruct(checked_prefix_path _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg) as (charge & last & Path & Rc & Slots & Work).
assert(Ma':mapped a) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
destruct(access_segment_price a z ret Ma' Seg) as (ws & q & fin & Receipt & Qpath & _ & _ & _ & Tok).
pose proof(caller_mark_unique _ _ _ _ _ Qpath _ Path) as ->.
assert(Chosen:exists widths,table_receipt a widths /\ (eval a(tx_field 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ has_word charge tokens_key(n2w(list_tokens widths))).
{ destruct(classical_dec(eval a(tx_field 0)=Some(ValWord(n2w 0)))) as [Legacy|Typed].
- exists [];split;[left;auto|split;[auto|exact(legacy_access_tokens a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as (ws & Receipt & Chose & Tok).
destruct(returning_sequence auth_branch floor_suffix charge last ret eq_refl Work) as (mid & B & Tail).
destruct Prices as (Nn & _ & Rec & _ & Size & _ & Cap & _).
assert(Nmid:has_word mid nkey n).
{ unfold has_word;rewrite(QaM.framed_sound nkey auth_branch eq_refl _ _ _ B Logic.I),(Slots nkey (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:has_word mid recipient r).
{ unfold has_word;rewrite(QaM.framed_sound recipient auth_branch eq_refl _ _ _ B Logic.I),(Slots recipient (or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:has_word mid tokens_key(n2w(list_tokens ws))) by (unfold has_word;rewrite(QaM.framed_sound tokens_key auth_branch eq_refl _ _ _ B Logic.I);exact Tok).
destruct(returned_floor_tokens mid _ ret n r ws Nmid Rmid Tmid Tail) as (v & Value).

assert(Fa:forall off,eval a(tx_field off)=eval s(tx_field off)) by (apply same_tx_fields;[exact TxA|exact Ma|exact(reached_domain _ _ _ _ R)]).
exists ws,(w2n n),(w2n r),v;split;[|split;[rewrite <-(Fa 0);exact Chose|auto]].
unfold table_receipt in *;destruct Receipt as [(-> & Tag)|(p & k & Addr & Nrows & Rows)].
- left;rewrite <-Fa;auto.
- right;exists p,k;rewrite <-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma) as Mem;change(memory a=memory s) in Mem;rewrite <-Mem;exact Rows.
Qed.
End Qc8T.

Module QdOi.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import QTA Qb1T.
Import Qc8T QXa QZo QY Qk7 Q58 Q0J.

Theorem admitted_rows {F} (s t:state 64 F) tx ret p count widths:
has_word s(strlit "tx")tx -> mapped s -> evaluate(validate_body,s)=(Some(panSem.Return ret),t) ->
eval s(tx_field 0)<>Some(ValWord(n2w 0)) ->
gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros Tx M Run Tag Base Num Len Keys Stored;pose proof(proj1 M) as C.
destruct(validate_gas_terms _ _ _ C Run)as(gas & reg & fl & _ & Val & _ & _ & Limit).

destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as (vs & pc & ls & rt & val & z & endst & Args & L & R & Calc & Cont & Tail).
assert(D:FLOOKUP guest_table(strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(intrinsic_body,Comb[One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L) as ->.
pose proof(transaction_parameter s _ _ _ _ _ _ _ Args D C L) as Param.
set(child:=set_locals ls(dec_clock s)) in *.
assert(Local:has_word child(strlit "tx")tx) by (unfold has_word,child;cbn [set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(intrinsic_floor_receipt child z val M Calc)as(ws & n & r & v & Receipt & _ & Data & Rec & ->).
pose proof(receipt_address_limit _ _ Receipt) as Rows.
assert(Same:widths=ws).
{ destruct Receipt as [(_ & Zero)|(q & m & Q & NumM & Cells)].
- exfalso;apply Tag;rewrite <-(same_tx_fields child s (eq_trans Local (eq_sym Tx)) eq_refl eq_refl 0);exact Zero.
- pose proof(table_field_read _ _ _ _ Local Q)as Bq.
pose proof(table_field_read _ _ _ _ Local NumM)as Bm.
change(gas_cell s tx 208=panSem.Word q)in Bq;change(gas_cell s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as <-;rewrite Num in Bm;injection Bm as <-.
eapply read_stored_widths;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws.

destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail) as (u & last & _ & Slots & End).
apply returned_expression in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret) in End.
rewrite(Slots _ (or_introl eq_refl)) in End;cbn [set_var set_locals locals] in End;rewrite FLOOKUP_UPDATE in End.
injection End as <-;unfold intrinsic_tuple in Val;injection Val as _ <-.
change(window_budget 1) with 31104957929 in Data;change(window_budget 24) with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec Len.
change (w2n(n2w((4*n+list_tokens widths)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216) in Limit.
rewrite w2n_n2w in Limit;unfold list_tokens in Limit.
rewrite N.mod_small in Limit by(change(dimword 64) with 18446744073709551616;lia).
pose proof(N.le_min_r (w2n gas) 16777216);lia.
Qed.
End QdOi.

Module QcKT.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import QTA Qb1T.
Import Qc8T QXa QZo QY Qk7 Q58 Q0J.

Import QdOi QH9.
Theorem charge_rows {F} mark target (u s:state 64 F) tx p count widths:
mapped s ->has_word s(strlit "tx")tx ->
mark charge_binding=false ->caller_path mark target u charge_binding s ->
eval s(tx_field 0)<>Some(ValWord(n2w 0)) ->
gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros M Tx No Path Tag Base Num Len Keys Stored.
unfold charge_binding in No,Path.
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ No Path) as(pc & ls & rt & v & z & (vs & Args & L & _) & Calc & _).
assert(D:FLOOKUP guest_table(strlit "validate_transaction")=Some
([(tx_key,One);(sender_key,One)],(validate_body,Comb[One;One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L) as ->.
pose proof(transaction_parameter s _ _ _ _ _ _ _ Args D (proj1 M) L) as Param.
set(child:=set_locals ls(dec_clock s)) in *.
assert(Local:has_word child(strlit "tx")tx) by (unfold has_word,child;cbn [set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
refine(admitted_rows child z tx v p count widths Local M Calc _ Base Num Len Keys Stored).
rewrite(same_tx_fields child s (eq_trans Local (eq_sym Tx)) eq_refl eq_refl 0);exact Tag.
Qed.
End QcKT.

Module QcKU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Ql9 QN QT Qab Qaa Qak Qav QU QVL Qao Qqh QWT Q0O QMp Qb6 Q0y Qbu QH9 QaL QVM QwV QlG QLa QaO Qai Qae Qad QXR Qat Qag QcW Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcKT Qk7 QTA QY Q58 QXa.
Local Abbreviation charge:=(binding_name "intrinsic").
Definition funded_widths {F}(s:state 64 F) tx:=
gas_cell s tx 0<>panSem.Word(n2w 0) ->
forall p n widths,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->
list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n n+2048*slots widths<=16777216.
Lemma charge_checks:
first_before charge price (transaction_after_fresh false)=Some charge_binding /\
spine_slot price (strlit "tx") charge_binding=true /\
read_only validation (before_mark price charge_binding)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem price_funded {F}(start m p:state 64 F)tx:
mapped start ->reached QG.entry_call start(transaction_after_fresh false)m ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
has_word p(strlit "tx")tx ->funded_widths p tx.
Proof.
intros M R Path Name Tag a n widths Base Count Len Keys Stored.
destruct charge_checks as(First & Slots & Read).
destruct(split_caller_path charge price _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ R (cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:has_word s(strlit "tx")tx)by(unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(before_mark_state _ _ _ _ _ Tail)as(last & Before & Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact validation_read_only).
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1 Ms) Before)as Kept.
pose proof(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold gas_cell in Tag,Base,Count;rewrite Mem in Tag,Base,Count,Stored.
refine(charge_rows price admission_binding p s tx a n widths Ms Tx eq_refl Tail _ Base Count Len Keys Stored).
intro Zero;exact(Tag(table_field_read _ _ _ _ Tx Zero)).
Qed.
End QcKU.

Module Qcir.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Ql9 QN QT Qab Qaa Qak Qav QU QVL Qao Qqh QWT Q0O QMp Qb6 Q0y Qbu QH9 QaL QVM QwV QlG QLa QaO Qai Qae Qad QXR Qat Qag QcW Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcKT Qk7 QTA QY Q58 QXa.
Import QcKU QZ QaCY QZo.
Definition priced_rows {F}(s:state 64 F) tx:=
exists a n widths,gas_cell s tx 208=panSem.Word a /\gas_cell s tx 216=panSem.Word n /\
list.LENGTH widths=w2n n /\stored_widths(memory s)a 0 widths /\
(gas_cell s tx 0<>panSem.Word(n2w 0) ->12000+1280*w2n n+2048*slots widths<=16777216).
Lemma price_before {F}(p en:state 64 F) tx hp:
located_widths en tx ->heap_ptr_at en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
funded_widths p tx ->priced_rows en tx.
Proof.
intros(a & n & widths & Base & Num & Len & K & S & (h & fp & sp & Ph & _ & Above & Region) & Low) H Words Fund.
unfold heap_ptr_at in H;rewrite (proj1 Ph) in H;injection H as <-.
assert(Header:forall i,i<=216 ->gas_cell p tx i=gas_cell en tx i).
{ intros i B;unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact S|]]]].
intros Tag;refine(Fund _ a n widths _ _ Len K _);try (rewrite Header by lia;assumption).
apply(transport_widths (memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qcir.
