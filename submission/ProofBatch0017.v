From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0010 ProofBatch0008 ProofBatch0003 ProofBatch0011 ProofBatch0012 ProofBatch0009 ProofBatch0015 ProofBatch0016 ProofBatch0014 ProofBatch0013 ProofBatch0001 ProofBatch0002.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words bitstring alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From InitE.Guest Require Ast Basic GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel BaselineArtifactLayout NatE Challenge Observations BaselineCompiler SourceDeclarations SourceFacts BackendConfigFacts MachineConfigCorrect MachineInterference.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option pair.
From Stdlib Require Lia Setoid NArith.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.encoders.riscv.proofs Require riscv_targetProof.
From InitE.Target Require ReducedTypes Configuration StateEmbedding StateAgreement TargetProperties ReducedEncoderStep ReducedEncoderPaths ReducedEncoderCases RegisterNameFacts.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.integer Require integer_word.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.cakeml.misc Require misc.
From Galette.HOL.examples.l3_machine_code.riscv.model Require riscv.
From Galette.HOL.examples.l3_machine_code.riscv.step Require riscv_step.
From Galette.HOL.src.relation Require relation.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require lab_to_target labLang wordLang backend lab_filter backend_common stack_to_lab stackLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_word word_to_stack wordConvs.
From Galette.cakeml.compiler.backend.semantics Require targetSem targetProps wordSem backendProps labSem labProps stackSem stackProps wordConvs.
From InitE.Baseline Require Submission BootstrapComposition BootstrapEvaluator BootstrapSteps Metadata SubmissionFacts BootstrapMemory BootstrapProgram BootstrapPrefix BootstrapCopyLoop BootstrapCopyInvariant BootstrapCopyChecked BootstrapCodeFacts BootstrapTail BootstrapInitialRelation BootstrapFfiTrace Artifacts NativeCompilerCorrectness BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation HeaderInstallation BitmapSeparation ArtifactFacts.
From Galette.cakeml.semantics.proofs Require evaluateProps semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From InitE.Compilation Require CompilerConfig Sections StackNames Frontend WordPipeline Stack RawCalls StackAllocation StackRemoval Target Complete ConcreteCertificate.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof backendProof.
From Galette.cakeml.pancake.proofs Require pan_to_targetProof.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_call comp_semantics.

Module Qz220.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz117 Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz1d0 Qz1a.
Definition only_call (f:mlstring) (price:N) (g:mlstring):=if bool_decide(g=f) then Some price else None.
Definition wrapper_fine child price decl:=normal_quote_using (fun _ _=>None) (only_call(strlit child)price) (function_body decl).
Lemma wrapper_fine_sound {F} root (s:state 64 F) child child_decl args shape price decl n:
FLOOKUP guest_table (strlit child)=Some(args,(function_body child_decl,shape)) ->
reached_budget root s (function_body child_decl) price ->
wrapper_fine child price decl=Some n -> reached_budget root s (function_body decl) n.
Proof.
intros D Pay Q;apply(reached_quote_with_loops root s (fun _ _=>None) (only_call(strlit child)price));[| |exact Q].
- intros f ps p ret k Fn P;unfold only_call in P;destruct(bool_decide _) eqn:B;[|discriminate P].
apply bool_decide_spec in B;subst f;rewrite D in Fn;injection Fn as _ <- _;injection P as <-;exact Pay.
- clear Q D Pay;generalize (function_body decl);fix IH 1;intro p;destruct p;cbn [reached_loops];try exact Logic.I;
try solve [split;apply IH|apply IH|intros;discriminate].
destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Theorem wrapper_chain_work {F} root (s:state 64 F) n:
reached_budget root s (function_body guestFn_run_attempt) n ->
reached_budget root s (function_body guestFn_verify_stateless_new_payload) (n+119).
Proof.
intro Base.
Local Ltac next_wrapper child body caller :=
lazymatch goal with Pay:reached_budget ?root ?s (function_body body) ?cost |- _ =>
let D:=fresh "Decl" in let Q:=fresh "Quote" in let Next:=fresh "Paid" in
assert(D:FLOOKUP guest_table(strlit child)=Some([(strlit "si",One)],(function_body body,One))) by (vm_compute;reflexivity);
first [assert(Q:wrapper_fine child cost caller=Some(cost+15)) by (change(Some(2+(1+((2+(cost+8))+2)))=Some(cost+15));f_equal;lia)
|assert(Q:wrapper_fine child cost caller=Some(cost+14)) by (change(Some(2+(2+(1+((2+(cost+5))+2))))=Some(cost+14));f_equal;lia)];
pose proof(wrapper_fine_sound root s child body _ _ cost caller _ D Pay Q) as Next;clear D Q
end.
next_wrapper "run_attempt" guestFn_run_attempt guestFn_attempt_l1.
next_wrapper "attempt_l1" guestFn_attempt_l1 guestFn_attempt_l2.
next_wrapper "attempt_l2" guestFn_attempt_l2 guestFn_attempt_l3.
next_wrapper "attempt_l3" guestFn_attempt_l3 guestFn_attempt_l4.
next_wrapper "attempt_l4" guestFn_attempt_l4 guestFn_attempt_l5.
next_wrapper "attempt_l5" guestFn_attempt_l5 guestFn_attempt_l6.
next_wrapper "attempt_l6" guestFn_attempt_l6 guestFn_attempt_l7.
next_wrapper "attempt_l7" guestFn_attempt_l7 guestFn_verify_stateless_new_payload.
match goal with Paid:reached_budget _ _ (function_body guestFn_verify_stateless_new_payload) ?cost |- _=>
replace (n+119) with cost by lia;exact Paid end.
Qed.
End Qz220.

Module Qz221.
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
Import Qz21d Qzf Qz6f Qza Qz70 Qzeb.
Open Scope N_scope.

(** Credit is a lower bound on scaled fine work left after paying for ticks. *)
Fixpoint reserve a b (allow:funname->N) (p:prog 64):N:=
let own:=a*statement_steps p in
match p with
|Seq x _=>own+reserve a b allow x
|While _ q=>N.min own (own+reserve a b allow q-b)
|Call _ f _|DecCall _ _ f _ _=>N.min own (own+allow f-b)
|_=>own end.
Definition affordable_call a b (allow:funname->N) (p:prog 64) f:=b<=?a*statement_steps p+allow f.
Fixpoint affordable a b allow (p:prog 64):bool:=match p with
|Tick=>false
|Seq x y|If _ x y=>affordable a b allow x && affordable a b allow y
|Dec _ _ _ q=>affordable a b allow q
|While _ q=>(b<=?a*statement_steps p+reserve a b allow q)&&affordable a b allow q
|Call k f _=>affordable_call a b allow p f && match k with
|Some(_,Some(_,(_,h)))=>affordable a b allow h|_=>true end
|DecCall _ _ f _ q=>affordable_call a b allow p f && affordable a b allow q
|_=>true end.
Definition lookup_reserve (table:fmap funname N) f:=match FLOOKUP table f with Some n=>n|None=>0 end.
Definition reserve_pass a b table:=FUPDATE_LIST FEMPTY
(List.map(fun fn=>let '(f,(_, (p,_))):=fn in (f,reserve a b (lookup_reserve table) p)) (functions guestAst)).
Fixpoint reserves a b depth:=match depth with O=>FEMPTY|S d=>reserve_pass a b (reserves a b d) end.
Definition valid_function a b allow (fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in affordable a b allow p && (allow f<=?reserve a b allow p).



Definition guest_allow := lookup_reserve (reserves 1 2 2).
Definition surplus := reserve 1 2 guest_allow.
Definition valid := affordable 1 2 guest_allow.
Example guest_rate : List.forallb (valid_function 1 2 guest_allow) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque reserves guest_allow.
Lemma checked_lookup (fs:list (funname*(list(varname*shape)*(prog 64*shape)))) a b allow name args p rt :
List.forallb (valid_function a b allow) fs=true ->
FLOOKUP (FUPDATE_LIST FEMPTY fs) name=Some(args,(p,rt)) ->
affordable a b allow p=true /\ allow name<=reserve a b allow p.
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct (ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as [A B];split;[exact A|apply N.leb_le,B].
Qed.
Lemma rate_lookup name args p rt : FLOOKUP guest_table name=Some(args,(p,rt)) ->
valid p=true /\ guest_allow name<=surplus p.
Proof. exact(checked_lookup (functions guestAst) 1 2 guest_allow name args p rt guest_rate). Qed.
Lemma rate_callee {F} (s:state 64 F) name (vs:list (v 64)) p ls rt :
code s=guest_table -> lookup_code (code s) name vs=Some(p,(ls,rt)) ->
valid p=true /\ guest_allow name<=surplus p.
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP guest_table name) as [[args [q sh]]|] eqn:L;[|discriminate].
destruct (andb _ _);[|discriminate];intros [= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
Local Opaque guest_table guest_allow statement_steps evaluate.
End Qz221.

Module Qz222.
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
Import Qz21d Qzf Qz6f Qza Qz70 Qzeb.
Open Scope N_scope.

Import Qz221.
Local Opaque guest_table guest_allow statement_steps evaluate.
Section Simulation.
Context {F:Type}.
Definition priced_run (f:@subrun F) p := forall st k,valid p=true -> code st=guest_table ->
f p st=Some k -> 2*clock st+surplus p<=k+2*clock (snd(evaluate(p,st))).
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run (work_layer statement_steps lower) p.
Proof.
intros low p;induction p;intros st k V M W.
all:try discriminate V.
all:try solve [lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof (source_cost_sound q 0 eq_refl st) end;
cbn [work_layer] in W;injection W as <-;unfold surplus;cbn [reserve];lia].
all:pose proof V as Whole.
all:unfold valid in V;cbn [affordable] in V;try apply Bool.andb_true_iff in V as [V1 V2].
all:try match type of V1 with affordable_call _ _ _ ?q ?f=true =>
unfold affordable_call in V1;apply N.leb_le in V1;
assert(P:2+surplus q<=statement_steps q+guest_allow f) by
(unfold surplus;cbn [reserve];lia) end.
all:try match type of W with work_layer _ _ (While ?e ?q) _=_ =>
apply N.leb_le in V1;
assert(P:2+surplus (While e q)<=statement_steps (While e q)+surplus q) by
(unfold surplus;cbn [reserve];lia) end.
all:try match type of W with work_layer _ _ (Seq ?q ?r) _=_ =>
assert(Cseq:surplus (Seq q r)=1*statement_steps (Seq q r)+surplus q) by reflexivity end.
all:try lazymatch type of W with work_layer _ _ ?q _=_ =>
assert(cap:surplus q<=statement_steps q) by (unfold surplus;cbn [reserve];lia) end.
all:rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate;
cbn [work_layer] in W.
- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try (try injection W as <-; cbn [snd]; lia).
destruct (work_layer statement_steps lower p _) as [n|] eqn:A; [|discriminate W].
pose proof (IHp (set_locals (locals st |+ (m,v)) st) _ V M A) as C. destruct (evaluate (p,_)); injection W as <-.
cbn [snd clock set_locals] in *; lia.
- destruct (work_layer statement_steps lower p1 st) as [n|] eqn:A;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E; try discriminate W;
pose proof (IHp1 _ _ V1 M A) as C; rewrite E in C; cbn [snd] in *.
+ injection W as <-; lia.
+ destruct (work_layer statement_steps lower p2 t) as [more|] eqn:B; [|discriminate].
pose proof (IHp2 _ _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; lia.
- destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cbn [snd]; lia).
destruct (negb _); match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer statement_steps lower q t) eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof (IH _ _ ltac:(assumption) M A) end end;
injection W as <-; lia.
- unfold enters_loop in W. destruct (eval st e) as [[[w]|fs|name fs]|]; try (try injection W as <-; cbn [snd]; lia).
destruct (negb (bool_decide _)); [|try injection W as <-; cbn [snd]; lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd];lia|].
cbn [negb andb] in W. rewrite ?fix_clock_evaluate.
destruct (work_layer statement_steps lower p (dec_clock st)) as [n|] eqn:A;
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E; try discriminate W.
pose proof (IHp (dec_clock st) _ V2 M A) as C. rewrite E in C. change (2*(clock st-1)+surplus p<=n+2*clock t) in C.
destruct r as [[]|]; cbn [repeats_loop] in W;
try solve [injection W as <-; cbn [snd]; lia].
all: destruct (lower (While e p) t) as [more|] eqn:B; [|discriminate W];
pose proof (low (While e p) t _ Whole (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; lia.
- unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cbn [snd];lia].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cbn [snd];lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd];lia|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee _ _ _ _ _ _ M L) as [valid credit].
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. change (2*(clock st-1)+surplus body<=n+2*clock t) in C.
destruct r as [[]|]; destruct o as [[dest [[tag [var h]]|]]|]; cbn beta iota in W,V2;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; lia].
all: repeat match goal with
| |- context [if ?test then _ else _] => destruct test
| dest : option (varkind * _) |- _ => destruct dest as [[? ?]|]
| |- context [FLOOKUP ?m ?v] => destruct (FLOOKUP m v)
end; try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
try solve [injection W as <-; cbn [snd clock set_kvar set_var set_global upd_locals set_locals set_globals empty_locals]; lia].
all: match goal with |- context [evaluate (?h,?u)] =>
destruct (lower h u) as [more|] eqn:B; [|discriminate W];
pose proof (low h u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D end;
injection W as <-; cbn [clock set_var upd_locals set_locals] in D; lia.
- unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cbn [snd];lia].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cbn [snd];lia].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cbn [snd];lia|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee _ _ _ _ _ _ M L) as [valid credit].
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. change (2*(clock st-1)+surplus body<=n+2*clock t) in C.
destruct r as [[]|]; cbn beta iota in W;
try solve [injection W as <-; cbn [snd clock empty_locals set_locals]; lia].
destruct (andb _ _); [|injection W as <-; cbn [snd]; lia].
match type of W with context [lower ?q ?u] =>
destruct (lower q u) as [more|] eqn:B; [|discriminate W];
pose proof (low q u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D; destruct (evaluate (q,u)) end.
injection W as <-; cbn [snd clock set_var upd_locals set_locals] in *; lia.
Qed.
Theorem priced_work_clock p (s:state 64 F) k :
valid p=true -> code s=guest_table -> source_work statement_steps p s=Some k ->
2*clock s+surplus p<=k+2*clock (snd(evaluate(p,s))).
Proof.
assert (H:forall d p,priced_run (work_at statement_steps d) p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qz222.

Module Qz223.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz6f Qz70.
Open Scope N_scope.

Import option.
Import extra.
Import Qzeb Qza.
Definition clock_charge (p : prog 64) : N :=
match p with Tick | While _ _ | Call _ _ _ | DecCall _ _ _ _ _ => 1 | _ => 0 end.
Section Covers.
Context {F : Type}.
Variable charge : prog 64 -> N.
Hypothesis pays_clock : forall p, clock_charge p<=charge p.
Definition covers (f : @subrun F) p :=
forall s k, f p s=Some k -> clock s <= k+clock (snd (evaluate (p,s))).






End Covers.

Import Ast.
Import SourceSemantics.
Import Qz15 Qz26 Qz25.

(** This bound quantifies only over executions of the installed guest that
    realize the outcome. The input and its memory are kept in scope. *)
Definition input_work_budget input out budget :=
forall ctxt s0 k res t work,
decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst=Some s0 ->
evaluate (entry_call,set_clock k s0)=(res,t) -> source_outcome res out ->
source_work statement_steps entry_call (set_clock k s0)=Some work -> work<=budget.
End Qz223.

Module Qz224.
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
End Qz224.

Module Qz225.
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
Import Qz224.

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
End Qz225.

Module Qz226.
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
Import Qz224 Qz225.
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
{ unfold s2; rewrite Et. apply Qz225.priced_all; rewrite Et in Hstep,Hrel; assumption. }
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
End Qz226.

Module Qz227.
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
Import Qz226.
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
End Qz227.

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
Import Qz226 Qz227.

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

Module Qz229.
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
Import LabPrice Qz226 Qz227.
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
End Qz229.

Module Qz22a.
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
Import LabPrice Qz229 Qz226.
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
End Qz22a.

Module Qz22b.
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
Import Qz229.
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
End Qz22b.

Module Qz22c.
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
Import LabPrice Qz226 Qz227.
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
End Qz22c.

Module Qz22d.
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
Import LabPrice Qz229 Qz22a Qz22b Qz22c.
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
End Qz22d.

Module Qz22e.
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
Import LabPrice Qz229 Qz22a Qz22b Qz22c.
Import Qz22d.

(** Traverse the layout backwards. The first component counts bytes before
    the first executable line. They are paid by the preceding fall-through
    instruction, even when the labels belong to the next section. *)
End Qz22e.

Module Qz22f.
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
Import Qz225 Qz226.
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
Import Qz0.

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
End Qz22f.

Module Qz230.
Import Base.
Import list.
Import sptree.
Import backend lab_filter lab_to_target.
Import CompilerConfig Sections.
Import BaselineCompiler.
Import Qz22e.
Import Metadata.
Open Scope N_scope.

Definition filtered_guest := lab_filter.filter_skip Sections.sections.
Definition baseline_lab_config := lab_conf baselineBackendConfig.
Definition layout_ffis := TAKE baselineFirst baselineNames.
Definition guest_layout := remove_labels (init_clock baseline_lab_config) ac 0 LN layout_ffis filtered_guest.



(** Uses the same FFI prefix and section filtering as priced_lab_entry. *)


Local Opaque guest_layout.
End Qz230.

Module Qz231.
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
Import LabPrice Qz229 Qz22a Qz22b Qz22c.
Import Qz22d.

Import Qz22e Qz22f Qz0.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.


(** A simulated baseline Lab image cannot execute Install. Its machine
    configuration includes mapped writes, and the compiler invariant
    permits dynamic installation only with exclusively external FFIs. *)



(** A Lab halt supplies the non-timeout needed by the baseline certificate.
    Simulation is preserved when the Lab clock is set to the proved bound. *)










(** Accept the clock chosen by the upstream compiler simulation. Only
    consumed Lab ticks enter the score. A halting instruction can observe
    the clock without decrementing it, hence the final extra dispatch. *)
End Qz231.

Module Qz232.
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
Import LabPrice Qz229 Qz22a Qz22b Qz22c.
Import Qz22d.

Import Qz22e Qz22f Qz0.
Import Configuration ReducedTypes.
Import Challenge NatE SourceSemantics Observations SubmissionModel.
Import GasLimit.
Import Submission BootstrapCopyChecked.


Import Qz230 Qz231.
Local Opaque guest_layout filtered_guest.






Definition guest_native_budget ticks := 23077 + 7*(1+ticks).
End Qz232.

Module Qz233.
Import Base.
Import arithmetic.
Import Qz232 Qz26.
Open Scope N_scope.

Definition lab_budget_from_attempt attempt :=
7313*(114948*SUC(source_overhead+attempt)+1)+7312.

Definition native_budget_from_attempt attempt :=
guest_native_budget (lab_budget_from_attempt attempt).



(** Strict comparison against the checked-out evm.fast submission/claim.json. *)
End Qz233.

Module Qz234.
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
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.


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
End Qz234.

Module Qz235.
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
End Qz235.

Module Qz236.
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
End Qz236.

Module Qz237.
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
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.


Import Qz234 Qz49.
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
End Qz237.

Module Qz238.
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
Import Qz235 Qz236.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qz230.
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
End Qz238.

Module Qz239.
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
Import Qz235 Qz236.
Section Entry.
Context {a : N} {B C Ffi : Type}.



End Entry.
End Qz239.

Module Qz23a.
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
Import Qz235 Qz236.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qz230.
Import Configuration ReducedTypes.
Import Challenge NatE Parameters SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import Qz237 Qz238 Qz232 Qz239 Qz0.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Definition guest_lab_start input ms :=
align_dm (align_sdm (make_init (machineConfig baselineSubmission) (sourceFfi input) bootstrapEndpoint
(packedWordMemory installedMemory) baselineDataDomain submissionSharedDomain ms Sections.sections (lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w (LENGTH nativeCode))%w 3788 (fun _=>(guest_target_config,[])))).
End Qz23a.

Module Qz23b.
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
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.


Import Qz234 Qz49.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23a Qz238 Qz237.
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
Lemma checked_guest_stack : stack_to_labProof.good_code guest_frame_reg Qz237.guest_stack.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) stack_oracle (named_start input ms).
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle StackAllocation.allocated (removed_start input ms).
Proof.
pose proof (stack_to_labProof.initialization_discharge guest_names (backend.data_conf baselineBackendConfig) false (asm.addr_offset ac)
guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location Qz237.guest_stack stack_oracle
(fromAList StackNames.renamed) stack_oracle guest_saved (guest_lab_start input ms) checked_guest_stack) as D.
assert (saved : EVERY (fun r=>@bool_decide (stack_names.find_name guest_names (r+guest_frame_reg-2) IN guest_saved) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as [<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize (D ltac:(intros;repeat split;reflexivity) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) riscv_names_bijective saved).
unfold Qz237.guest_stack in D. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq in D.
unfold removed_start,named_start. rewrite <-StackRemoval.removed_eq. exact D.
Qed.
End Qz23b.

Module Qz23c.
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
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.


Import Qz234 Qz49.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23a Qz238 Qz237.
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
Import Qz23b.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact (guest_memory_setup input ms R)].
Qed.
End Qz23c.

Module Qz23d.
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
End Qz23d.

Module Qz23e.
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
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.


Import Qz234 Qz49.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23a Qz238 Qz237.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz23b Qz23c Qz4d Qz23d.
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
guest_frame_reg (asm.addr_offset ac) bitmaps Qz237.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold Qz237.guest_stack,guest_data_conf. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq.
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
End Qz23e.

Module Qz23f.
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
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.


Import Qz234 Qz49.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qz23a Qz238 Qz237.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz23b Qz23c Qz4d Qz23d.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz23e.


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
End Qz23f.
