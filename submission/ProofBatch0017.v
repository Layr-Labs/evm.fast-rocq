From Candidate Require Import ProofBatch0015 ProofBatch0016 ProofBatch0000 ProofBatch0001 ProofBatch0014 ProofBatch0007 ProofBatch0003 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0011 ProofBatch0005 ProofBatch0002 ProofBatch0012 ProofBatch0004 ProofBatch0013.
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
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require backend_common labLang stack_to_lab stackLang wordLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_stack backend word_to_word lab_to_target wordConvs word_depth.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps wordSem targetSem backendProps stackSem stackProps wordConvs targetProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof backendProof word_depthProof word_simpProof data_to_word_gcProof.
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
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapCopyChecked BootstrapInstalledMemory NativeEntryResources PackedWordMemory InstallationDomains SourceMemoryInstallation BootstrapMemory BaselineCertificate.
From InitE.Target Require RegisterNameFacts Configuration.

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

Module Qz221.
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
End Qz221.

Module Qz222.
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

Import Qz21e Qz1f1 Qz21f AllocationInit Qz221.



Local Opaque StackNames.renamed StackAllocation.allocated StackRemoval.removed RawCalls.rawCalls Stack.stackResult WordPipeline.optimized.
Definition guest_data_conf := backend.data_conf baselineBackendConfig.
Definition guest_raw_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList (snd(snd(snd Stack.stackResult)))) co s.
Import Qz1de.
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
End Qz222.

Module Qz223.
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
End Qz223.

Module Qz224.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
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
guest_frame_reg (asm.addr_offset ac) bitmaps Qz1f4.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold Qz1f4.guest_stack,guest_data_conf. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq.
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
End Qz224.

Module Qz225.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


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
End Qz225.

Module Qz226.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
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
End Qz226.

Module Qz227.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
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
End Qz227.

Module Qz228.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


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
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps Qz1f4.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps Qz1f4.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End Qz228.

Module Qz229.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.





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
End Qz229.

Module Qz22a.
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

Import Qz20a.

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
End Qz22a.

Module Qz22b.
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
End Qz22b.

Module Qz22c.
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

Import Qz20a.

Import Qz22a Qz22b.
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
End Qz22c.

Module Qz22d.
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

Import Qz21e Qz1f1 Qz21f AllocationInit Qz221.



Import Qz222 Qz22c.


Import Qz1de.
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
End Qz22d.

Module Qz22e.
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
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qz1f8 Qz1f9 Qz222 Qz223.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qz224.


Import Qz225.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qz226.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qz227 Qz205 Qz206 Qz207 Qz20a.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qz228 Qz229 Qzf9 Qzf8 Qze9 Qz22 Qz1f Qz20c Qz22d.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import Qz1de.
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
End Qz22e.

Module Qz22f.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qz1dc Qz1dd Qz1df Qz10 Qzc Qz1d Qz1de Qz22 Qz5 Qzf9 Qz22e Qze9.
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
End Qz22f.

Module Qz230.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qzcf Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz7e Qz1cd Qz1ce Qz1d6.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz1d9 Qz1da Qz1db Qz22f Qz1df Qz1de Qz1d Qz22 Qzf9 Qze9.
Definition attempt_entry_grade n:=1+main_body_price merkle_segment_price (n+119).
Lemma entry_shared_decls {F} ds (s t:state 64 F):
evaluate_decls s ds=Some t ->sh_memaddrs t=sh_memaddrs s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Lemma installed_entry_grade {F} (s:state 64 F) n:
mapped s ->sh_memaddrs s=sharedDomain ->
reached_budget Qz1d.entry_call s (function_body guestFn_run_attempt) n ->
Qzd2.work_at s Qz1d.entry_call (attempt_entry_grade n).
Proof.
intros M D A r t k.
pose proof(main_reached_work Qz1d.entry_call s merkle_segment_price (n+119) D
(everywhere_reached _ _ _ _ merkle_segments_work) (wrapper_chain_work _ _ _ A)) as Main.
pose proof(reached_quote_with_loops Qz1d.entry_call s (fun _ _=>None)
(only_call(strlit "main")(main_body_price merkle_segment_price (n+119)))) as Lift.
refine (Lift _ Qz1d.entry_call (attempt_entry_grade n) Logic.I eq_refl s r t k (reached_root _ _) M).
- intros f args p sh price Decl Q;unfold only_call in Q;destruct(bool_decide _) eqn:B;[|discriminate Q].
apply bool_decide_spec in B;subst f;injection Q as <-.
assert(L:FLOOKUP guest_table(strlit "main")=Some([], (function_body guestFn_main,One))) by (vm_compute;reflexivity).
rewrite L in Decl;injection Decl as _ <- _;exact Main.
Qed.
Definition attempt_on_input input out n:=
forall ctxt s0 k res t,decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1d.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->
reached_budget Qz1d.entry_call (set_clock k s0) (function_body guestFn_run_attempt) n.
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
Theorem installed_attempt_certificate n:
(forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out ->attempt_on_input input out n) ->
Certificate(with_budget baselineSubmission(installed_attempt_score n))(finite(installed_attempt_score n)).
Proof.
intros Pay;apply (half_native_certificate (attempt_entry_grade n));intros input Cap out events Run Covered.
exact(installed_attempt_budget _ _ _ (Pay input Cap out events Run Covered)).
Qed.
End Qz230.

Module Qz231.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import Qz3e Qz5a.
Import Qz18c Qz7b Qzc Qz10.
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
End Qz231.

Module Qz232.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz231 Qz3d Qz6a Qz7d Qz7b Qz3 Qz5 Qzc Qz10 Qz17 Qz12.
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
End Qz232.

Module Qz233.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz232 Qz52 Qzcf Qzce Qzbe Qz7d Qz1ca Qz1c9 Qzb Qzd6 Qz5 Qz3 Qz7b Qzc.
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
End Qz233.

Module Qz234.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import Qz5a Qz7b Qzc.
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
Import Qz3 Qz5 Qzce Qzbe Qz233 Qz7d.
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
End Qz234.

Module Qz235.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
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
End Qz235.

Module Qz236.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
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
Import Qz234.
Definition attempt_prices si ph eb f:=
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes") then Some versioned_scan_price else attempt_fixed_prices f.
Definition fine_attempt_quote si ph eb:=normal_quote (attempt_prices si ph eb) (function_body guestFn_run_attempt).
Import Qz235.
Definition pending_price (si ph eb:N) f:=
if bool_decide(f=strlit "execute_block") then eb else
if bool_decide(f=strlit "payload_header") then ph else si.
Definition open_attempt_env f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f]) else option_map static_cost (if bool_decide(f=strlit "is_valid_versioned_hashes") then Some versioned_scan_price else attempt_fixed_prices f).
Definition fixed_attempt_work:=358531296895923429249071799423985120077309291951829286287985426715806731383808634138.
Example attempt_structure:fine_open_quote open_attempt_env (function_body guestFn_run_attempt)=Some(fixed_attempt_work,map strlit ["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma attempt_prices_agree si ph eb f:quoted_by (pending_price si ph eb) (open_attempt_env f) (attempt_prices si ph eb f).
Proof.
unfold open_attempt_env,attempt_prices;destruct(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,pending_price;rewrite ?E,?P;cbn [fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem attempt_quote_affine si ph eb:fine_attempt_quote si ph eb=Some(fixed_attempt_work+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (attempt_prices_agree si ph eb) _ _ attempt_structure) as Eq;unfold fine_attempt_quote.
rewrite Eq;change(Some(fixed_attempt_work+(si+(ph+(eb+0))))=Some(fixed_attempt_work+si+ph+eb));f_equal;lia.
Qed.
Example attempt_decls:
FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)) /\
FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(function_body guestFn_payload_header,One)) /\
FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(function_body guestFn_execute_block,One)) /\
FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(versioned_program,One)).
Proof. vm_compute;repeat split. Qed.
Local Opaque guest_table attempt_fixed_prices fixed_attempt_work.
Theorem reached_attempt_work {F} root (start:state 64 F) si ph eb:
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (fixed_attempt_work+si+ph+eb).
Proof.
intros Si Ph Eb;refine(reached_quote_sound root start _ (attempt_prices si ph eb) _ _ _ (default_loops _) (attempt_quote_affine si ph eb)).
intros f ps p sh n D;unfold attempt_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;apply everywhere_reached;exact(versioned_scan_sound _ versioned_scan_checked). }
intros Price;apply everywhere_reached;exact(attempt_fixed_sound _ _ _ _ _ D Price).
Qed.
End Qz236.

Module Qz237.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qzcf Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz7e Qz1cd Qz1ce Qz1d6.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz1d9 Qz1da Qz1db Qz22f Qz1df Qz1de Qz1d Qz22 Qzf9 Qze9.
Import Qz230 Qz236.
Definition phase_score si ph eb:=installed_attempt_score(fixed_attempt_work+si+ph+eb).
Definition installed_phases input out si ph eb:=forall ctxt s0 k res t,
decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1d.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->
let start:=set_clock k s0 in let root:=Qz1d.entry_call in
reached_budget root start (function_body guestFn_state_init) si /\
reached_budget root start (function_body guestFn_payload_header) ph /\
reached_budget root start (function_body guestFn_execute_block) eb.
Theorem phase_certificate si ph eb:
(forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out ->installed_phases input out si ph eb) ->
Certificate(with_budget baselineSubmission(phase_score si ph eb))(finite(phase_score si ph eb)).
Proof.
intro Paid;apply(installed_attempt_certificate (fixed_attempt_work+si+ph+eb)).
intros input Gas out events E O ctxt s0 k res t C D Run Outcome.
destruct(Paid input Gas out events E O ctxt s0 k res t C D Run Outcome) as (Si & Ph & Eb).
exact(reached_attempt_work Qz1d.entry_call (set_clock k s0) _ _ _ Si Ph Eb).
Qed.
End Qz237.

Module Qz238.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qz9f Qz60 Qzb3 Qzb8 Qzb4 Qzae Qz61 Qz62 Qz5c Qzaf Qz32 Qz5d Qz1b Qz6f.
Import Qzb9 Qz1f Qz20 Qz34 Qz9d.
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
End Qz238.

Module Qz239.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68.
Import Qzb3 Qzb8 Qzb4 Qzae Qz61 Qz62 Qz5c Qzaf Qz32 Qz5d Qz1b Qz6f.
Import Qz238 Qzb9 Qz1f Qz20 Qz34 Qz9d Qz51 Qz52 Qza6 Qz4d.
Definition ordered_init_prices := fold_left add_nested init_dependencies
(witness_steps |+ (strlit "_decode_witness_node_body",ordered_witness_ticks)).
Definition ordered_function_ticks f := match FLOOKUP ordered_init_prices f with Some n=>n | None=>0 end.

Lemma ordered_body_price {F} : @arena_callee F (strlit "_decode_witness_node_body") ordered_witness_ticks.
Proof.
apply (arena_lookup _ [(strlit "db",One);(strlit "p",One);(strlit "n",One)] (function_body guestFn__decode_witness_node_body) One);[vm_compute;reflexivity|].
intros s r t M A E Nt;destruct (A eq_refl) as (hp & fp & sp & P & O).
refine (declaration_entry_budget _ _ _ _ r t E Nt).
eapply after_declarations_mono;[|exact (ordered_witness_entry s hp fp sp M P O)].
intros u Scan res z Run Good.
change (evaluate(Seq witness_scan (panLang.Return (Var Local (strlit "result"))),u)=(res,z)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(witness_scan,u)) as [[exit|] v] eqn:Loop;[injection Run as <- <-;exact (Scan _ _ Loop Good)|].
pose proof (Scan _ _ Loop ltac:(discriminate)) as Price;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _);[destruct (_<=?_)|];injection Run as <- <-;exact Price.
Qed.
Lemma mark_framed {F} : @frame_call F (strlit "scratch_mark").
Proof. eapply frame_entry;[exact mark_lookup|];apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity. Qed.

Lemma allocate_world_state {F} (s t:state 64 F) :
mapped s -> guest_arenas s -> evaluate(panLang.Call (Some(Some(Global,strlit "ws"),None)) (strlit "alloc") [panLang.Const(n2w 40)],s)=(None,t) -> guest_arenas t.
Proof.
intros M (hp & fp & sp & Ptr & O) E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;match type of E with context[lookup_code ?tab ?fn ?args]=>destruct (lookup_code tab fn args) as [[pc [ls sh]]|] eqn:L end;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct (alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) Ptr O L B) as (-> & _ & P & Ord & _).
exists (heap_next hp (n2w 40)),fp,sp;split;[|exact Ord];unfold arena_pointers;cbn [set_kvar set_global set_globals set_locals globals];rewrite !FLOOKUP_UPDATE;exact P.
Qed.
Lemma store_arenas {F} a e (s t:state 64 F) : mapped s -> guest_arenas s ->
evaluate(panLang.Store a e,s)=(None,t) -> guest_arenas t.
Proof. intros _ (hp & fp & sp & P & O) E;destruct (store_keeps_bindings _ _ _ _ E) as [_ G];exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact P|exact O]. Qed.
Lemma guard_arenas {F} g yes (s t:state 64 F) :
(forall (a b:state 64 F),code a=guest_table -> evaluate(yes,a)<>(None,b)) ->
mapped s -> guest_arenas s -> evaluate(If g yes panLang.Skip,s)=(None,t) -> guest_arenas t.
Proof. intros No M A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[exfalso;exact (No s t (proj1 M) E)|rewrite evaluate_eqn in E;injection E as <-;exact A]. Qed.

Lemma same_arena_price {F} f m n : @arena_callee F f m -> m=n -> @arena_callee F f n.
Proof. intros B <-;exact B. Qed.
Ltac ordinary_witness_price :=
match goal with |- @terminating_budget ?F ?p ?n =>
let price := eval vm_compute in (nested_quote witness_steps p) in
lazymatch price with Some ?m => eapply (nested_quote_sound witness_steps (@witness_steps_sound F) p m);vm_compute;reflexivity end end.
Ltac ordinary_witness_call :=
match goal with |- @arena_callee ?F ?f ?n =>
let price := eval vm_compute in (FLOOKUP witness_steps f) in
lazymatch price with Some ?m => apply ordinary_callee;exact (witness_steps_sound f m ltac:(vm_compute;reflexivity)) end end.
Ltac keep_prefix :=
first [apply allocate_world_state|apply store_arenas|apply guard_arenas;intros a b C;
first [exact (fun E=>mpt_fail_cannot_finish a b _ None C E I)|apply ends_path_sound;reflexivity]].
Ltac wrapper_price inner :=
first [apply ordinary_budget;ordinary_witness_price
|eapply scoped_decl;wrapper_price inner
|eapply (scoped_caught _ _ _ _ _ _ _ _);[exact inner|ordinary_witness_price]
|eapply (scoped_bind false);[exact inner|apply ordinary_budget;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply (scoped_bind true);[ordinary_witness_call|wrapper_price inner|intros _;first [apply mark_framed|apply memeq_frame|apply database_lookup_frame]]
|eapply (scoped_seq false);[wrapper_price inner|apply ordinary_budget;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price|wrapper_price inner|intros _ s0 t0;keep_prefix]].
Ltac price_wrapper d params result inner :=
eapply same_arena_price;[apply (arena_lookup _ params (function_body d) result);[vm_compute;reflexivity|unfold function_body;cbn [d body];wrapper_price inner]|vm_compute;reflexivity].

Theorem ordered_mpt_price {F} : @arena_callee F (strlit "_decode_witness_node_mpt") (ordered_function_ticks (strlit "_decode_witness_node_mpt")).
Proof. price_wrapper guestFn__decode_witness_node_mpt [(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)] One (@ordered_body_price F). Qed.
Theorem ordered_node_price {F} : @arena_callee F (strlit "_decode_witness_node") (ordered_function_ticks (strlit "_decode_witness_node")).
Proof. price_wrapper guestFn__decode_witness_node [(strlit "db",One);(strlit "p",One);(strlit "n",One)] One (@ordered_mpt_price F). Qed.
Theorem ordered_trie_price {F} : @arena_callee F (strlit "decode_witness_to_mpt") (ordered_function_ticks (strlit "decode_witness_to_mpt")).
Proof.
eapply same_arena_price.
2: shelve.
apply (arena_lookup _ [(strlit "db",One);(strlit "root_hash",One)] (function_body guestFn_decode_witness_to_mpt) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_decode_witness_to_mpt body].
eapply (scoped_bind true);[ordinary_witness_call| |intros _;apply memeq_frame].
eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply (scoped_bind true);[ordinary_witness_call| |intros _;apply database_lookup_frame].
eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply (scoped_bind false).
- exact (@ordered_node_price F).
- apply ordinary_budget. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
Theorem ordered_state_init_price {F} : @arena_callee F (strlit "state_init") (ordered_function_ticks (strlit "state_init")).
Proof.
eapply same_arena_price.
2: shelve.
apply (arena_lookup _ [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] (function_body guestFn_state_init) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_state_init body].
do 4 (eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix]).
eapply (scoped_bind false).
- exact (@ordered_trie_price F).
- apply ordinary_budget. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
End Qz239.

Module Qz23a.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qzcf Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz7e Qz1cd Qz1ce Qz1d6.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz1d9 Qz1da Qz1db Qz22f Qz1df Qz1de Qz1d Qz22 Qzf9 Qze9.
Import Qz230 Qz236.
Import Qz239 Qz5f Qz238 Qz1d8.
Import list.
Definition init_segment_work:=segment_price (function_body guestFn_state_init)
(ordered_function_ticks(strlit "state_init")).
Lemma reached_state_init_price {F} root (start:state 64 F):
(forall s,reached root start (function_body guestFn_state_init) s -> mapped s -> guest_arenas s) ->
reached_budget root start (function_body guestFn_state_init) init_segment_work.
Proof.
intros Layout s r t k R M E Nt W.
pose proof (proj1 attempt_decls) as D.
set(args:=[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]).
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table(strlit "state_init") vs=Some(function_body guestFn_state_init,(FEMPTY |++ ZIP(List.map fst args,vs),One))).
{ unfold lookup_code;rewrite D;change [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] with args.
assert(Dist:ALL_DISTINCT(List.map fst args)=true) by reflexivity;rewrite Dist.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
pose proof (@ordered_state_init_price F vs _ _ One L s r t M (fun _=>Layout s R M) E Nt) as T.
pose proof (source_segment_bound _ s k (proj1(guest_segment_lookup _ _ _ _ D)) (proj1 M) W) as B.
rewrite E in B;cbn [snd] in B;unfold init_segment_work,segment_price;lia.
Qed.


Import Qz237.
End Qz23a.

Module Qz23b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import Qz5a Qz7b Qzc.
Import Qz234 Qzba Qz1b.
Import string.
Import mlstring.
Import Ast.
Import Qz3 Qz5.
Definition trie_row_parts:=match function_body guestFn_build_mpt_indexed with
DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While g b) _)))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition trie_row:=snd trie_row_parts.
Definition trie_index:=indexed_address (strlit "slice_arr") (strlit "i") 16.
Lemma trie_row_reads {F} (s t:state 64 F):mapped s ->evaluate(trie_row,s)=(None,t) ->
exists w,eval s trie_index=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ s t E) as (vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & _).
destruct(seq_done _ _ _ _ Tail) as (v & Call & _).
set(mid:=set_var (strlit "klen") val (set_locals (locals s) z)) in *.
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
match type of Call with context[extra.OPT_MMAP _ ?es]=>destruct (extra.OPT_MMAP (eval mid) es) eqn:All;[|discriminate Call] end.
change (extra.OPT_MMAP (eval mid)
[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");
panLang.Load One trie_index;panLang.Load One (Op Add [Var Local(strlit "slice_arr");Panop Mul [Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])]=Some l) in All.
destruct(eval mid (panLang.Load One trie_index)) as [loaded|] eqn:Read.
2:{ cbn [extra.OPT_MMAP] in All;rewrite Read in All;
destruct(eval mid (Var Local(strlit "m"))), (eval mid (Var Global(strlit "mpt_key_scratch"))),
(eval mid (Var Local(strlit "klen")));discriminate All. }
assert(Map:mapped mid) by (exact(mapped_preserved _ _ _ _ Run M)).
destruct(loaded_inside false trie_index mid loaded (proj2 Map) Read) as (w & A & Inside).
destruct(indexed_inputs mid (strlit "slice_arr") (strlit "i") 16 _ A) as (base & idx & B & I & Eq);injection Eq as ->.
exists(indexed_word base idx 16);split;[|exact Inside].
unfold trie_index;apply indexed_eval;unfold has_word,mid in *;cbn [set_var set_locals locals] in B,I;
rewrite FLOOKUP_UPDATE in B,I;exact B || exact I.
Qed.

Definition trie_trip_limit:=window_budget 16.
Import Qz7e.
Theorem trie_rows_budget {F} root (start:state 64 F) b:reached_budget root start trie_row b ->
let g:=fst trie_row_parts in let c:=statement_steps (While g trie_row) in
reached_budget root start (While g trie_row) (c+(c+b)*trie_trip_limit).
Proof.
intros Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+index_rank (strlit "slice_arr") (strlit "i") 16 1 st).
assert (Bound:h<=c+(c+b)*rank s).
{ eapply (ranked_fine_work statement_steps g trie_row (fun st k=>mapped st /\ reached root start (While g trie_row) st /\ k=rank st) b);
[|exact(conj M (conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u [Map [At ->]] G nz clk B nt.
assert(Row:reached root start trie_row (dec_clock st)) by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price (dec_clock st) res u j Row Map B nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
- exfalso;exact(no_continue_checked trie_row eq_refl _ _ B).
- destruct(trie_row_reads (dec_clock st) u Map B) as (w & A & Inside).
destruct(indexed_inputs (dec_clock st) (strlit "slice_arr") (strlit "i") 16 _ A) as (p & i & P & I & Eq);injection Eq as ->.
pose proof(nested_stride_sound (strlit "slice_arr") trie_row 0 eq_refl (dec_clock st) p P) as Fixed.
pose proof(nested_stride_sound (strlit "i") trie_row 1 eq_refl (dec_clock st) i I) as Step.
rewrite B,(proj1 WORD_ADD_0) in Fixed;rewrite B in Step.
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with (w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ 16 Fixed Step),indexed_addr_advance.
unfold trie_index,dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord].
apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact Inside]. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,index_rank,trie_trip_limit,window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Example trie_window_checked:trie_trip_limit=1944059872.
Proof. vm_compute;reflexivity. Qed.
End Qz23b.

Module Qz23c.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Definition trie_helpers:=add_with_ticks validation_prices (strlit "mpt_new").
Definition trie_fixed f:=normal_lookup trie_helpers f.
Definition trie_prices_at (update digest:N) f:=
if bool_decide(f=strlit "mpt_set") then Some update else
if bool_decide(f=strlit "mpt_root") then Some digest else trie_fixed f.
Definition trie_extra row (g:exp 64)(body:prog 64):=Some((statement_steps(While g body)+row)*trie_trip_limit).


Definition trie_fine_work update digest:=7776239615+1944059872*(350488137400481480873+update)+digest.
Ltac reduce_trie_calls update digest:=
change (trie_prices_at update digest (strlit "heap_mark")) with (Some 2);
change (trie_prices_at update digest (strlit "heap_release")) with (Some 5);
change (trie_prices_at update digest (strlit "rlp_encode_word")) with (Some 350488137400481480848);
change (trie_prices_at update digest (strlit "mpt_new")) with (Some 100);
change (trie_prices_at update digest (strlit "mpt_set")) with (Some update);
change (trie_prices_at update digest (strlit "mpt_root")) with (Some digest).




Lemma trie_fixed_sound {F}:@normal_env F trie_fixed.
Proof. exact(add_with_ticks_sound validation_prices (strlit "mpt_new") (@validation_prices_sound F)). Qed.
Local Opaque trie_fixed.
Lemma trie_reached_prices {F} root (start:state 64 F) update digest:
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_env root start (trie_prices_at update digest).
Proof.
intros U R f ps p sh n D;unfold trie_prices_at.
destruct(bool_decide(f=strlit "mpt_set")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact U. }
destruct(bool_decide(f=strlit "mpt_root")) eqn:C2.
{ apply bool_decide_spec in C2;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact R. }
intros Q;apply everywhere_reached;exact(@trie_fixed_sound F f ps p sh n D Q).
Qed.
End Qz23c.

Module Qz23d.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz235.
Section OpenLoops.
Variable symbolic:exp 64->prog 64->option open_cost.
Fixpoint symbolic_loop_quote (env:mlstring->option open_cost) (p:prog 64):option open_cost:=
prefix_open (statement_steps p) (match p with
|Dec _ _ _ q=>symbolic_loop_quote env q
|Seq a b=>sum_open (symbolic_loop_quote env a)(symbolic_loop_quote env b)
|If _ a b=>join_open max_static (symbolic_loop_quote env a)(symbolic_loop_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q)))) f _=>sum_open (env f)(symbolic_loop_quote env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(static_cost 0) end).
Theorem symbolic_loop_correct loops prices env callee:(forall g b,quoted_by prices (symbolic g b)(loops g b)) ->(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (symbolic_loop_quote env p)(normal_quote_using loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;apply prefix_quoted;try solve[exact(static_quoted prices (Some 0))|apply Loops|apply IH|apply sum_quoted;apply IH|apply max_quoted;apply IH|apply sum_quoted;[apply Calls|apply IH]].
destruct o as [[dst [[tag [key h]]|]]|];try apply Calls;apply sum_quoted;[apply Calls|apply IH].
Qed.

End OpenLoops.
Definition open_loop_quote (loops:exp 64->prog 64->option N):=
symbolic_loop_quote (fun g b=>option_map static_cost (loops g b)).
Lemma open_loop_correct loops prices env callee:(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (open_loop_quote loops env p)(normal_quote_using loops callee p).
Proof. apply symbolic_loop_correct;intros;apply static_quoted. Qed.
End Qz23d.

Module Qz23e.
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
Import Qz7 Qz1 Qz3 Qz7d Qzfe Qzd2 Qzc Qz17 Qz5 Qzb Qzce Qz107 Qz14b Qzd4 Qz7b Qz9 Qza Qz14d Qz2 Qz7c Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz1cb Qz1cc Qz1ca Qzd3 Qz173 Qz14c Qz170 Qzbc.
Import Qz1ce.
Import Qz1d8 Qz1f Qzcf Qz23 Qz1e.
Import list.

Import Qz1d9 Qz30 Qz58 Qz1ce Qz7e.
Import Qz236 Qz23b Qzbe.
Import Qz23c Qz8d Qz34 Qz72.
Definition payload_deps:=List.map strlit ["rlp_bytes_encoded_len";"rlp_word_encoded_len";"withdrawal_rlp_len";"block_rlp_length";"rlp_finish_list";"encode_withdrawal_rlp";"encode_execution_requests";"sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish";"sha256";"compute_requests_hash"].
Definition payload_tick_table:=fold_left add_nested payload_deps (header_costs |+ (strlit "sha256",sha_ticks)).
Definition payload_fixed:=routine_price payload_tick_table.
Definition header_env (trie:N) f:=if bool_decide(f=strlit "build_mpt_indexed") then Some trie else payload_fixed f.
Import Qz23d Qz235.
Definition withdrawal_loop:=counted_loop_extra payload_fixed 1.
Definition header_fine_calc trie:=normal_quote_using withdrawal_loop (header_env trie) (function_body guestFn_payload_header).
Definition symbolic_header_price f:=if bool_decide(f=strlit "build_mpt_indexed") then Some(0,[f])
else option_map static_cost (payload_fixed f).
Definition header_fixed_work:=27726207308597639136739510229484723174299859.
Example header_structure:open_loop_quote withdrawal_loop symbolic_header_price (function_body guestFn_payload_header)=Some(header_fixed_work,[strlit "build_mpt_indexed";strlit "build_mpt_indexed"]).
Proof. vm_compute;reflexivity. Qed.
Lemma header_reflects trie:header_fine_calc trie=Some(header_fixed_work+2*trie).
Proof.
assert(C:forall f,quoted_by (fun _=>trie) (symbolic_header_price f) (header_env trie f)).
{ intros f;unfold symbolic_header_price,header_env;destruct(bool_decide _);[|apply static_quoted].
intros t [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
pose proof(open_loop_correct _ _ _ _ C _ _ header_structure) as H;unfold header_fine_calc;rewrite H;f_equal;
change (header_fixed_work+(trie+(trie+0))=header_fixed_work+2*trie);lia.
Qed.
Lemma payload_fixed_sound {F}:@normal_env F payload_fixed.
Proof.
apply routine_price_sound;apply(fold_property add_nested (@term_sound F) (@add_nested_sound F)).
apply put_term;[apply header_costs_sound|exact sha_budget].
Qed.
Lemma withdrawal_checks {F} p:@loop_obligations withdrawal_loop F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [loop_obligations];try exact I;try solve [split;apply IH|apply IH].
- intros extra Q;unfold withdrawal_loop in Q;cbn [counted_loop_extra] in Q.
destruct(normal_quote_using _ payload_fixed p) as [n|] eqn:B;[|discriminate].
exact(terminating_iteration_price _ _ _ _ Q (normal_quote_using_sound _ _ (@payload_fixed_sound F) _ _ (default_loops p) B)).
- destruct o as [[dst [[tag [v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque payload_fixed.
End Qz23e.

Module Qz23f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c7 Qz1c8 Qz233 Qz7e Qz7b Qz7d Qzc Qz10 Qz11 Qz5 Qz3 Qz17 Qzf Qz1a2 Qz195.
Open Scope N_scope.
Definition row_fees (processing:N) f:=if bool_decide(f=strlit "process_transaction") then Some processing
else if bool_decide(f=strlit "decode_transaction") then Some mapped_decoder_price else None.
Lemma row_quote processing:normal_quote (row_fees processing) tx_iteration=Some(26+mapped_decoder_price+processing).
Proof.
change (Some (14+(mapped_decoder_price+(1+(1+(1+((3+processing)+(1+(1+4))))))))=Some(26+mapped_decoder_price+processing));f_equal;lia.
Qed.
Lemma priced_row {F} root (start:state 64 F) processing:
reached_budget root start tx_body processing -> reached_budget root start tx_iteration (26+mapped_decoder_price+processing).
Proof.
intro P;refine(reached_quote_sound root start _ _ _ _ _ (default_loops _) (row_quote processing)).
intros f ps p sh n D;unfold row_fees;destruct(bool_decide(f=strlit "process_transaction")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact P. }
destruct(bool_decide(f=strlit "decode_transaction")) eqn:C2;[|discriminate].
apply bool_decide_spec in C2;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_transaction,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply everywhere_reached,mapped_decoder_budget.
Qed.
Import Qzba.
Section LoopCredit.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable credit:state 64 F->N.

(** A completed row leaves the remaining processing credit for the next row.
    Every other exit can consume the entire balance. *)


Definition row_fixed:=30+mapped_decoder_price.





End LoopCredit.
Import GasLimit.
Section FundedLoop.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variables (available credit:state 64 F->N).






End FundedLoop.
End Qz23f.
