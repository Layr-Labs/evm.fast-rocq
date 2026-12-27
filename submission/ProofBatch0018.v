From Candidate Require Import ProofBatch0002 ProofBatch0017 ProofBatch0001 ProofBatch0000 ProofBatch0007 ProofBatch0003 ProofBatch0010 ProofBatch0008 ProofBatch0011 ProofBatch0012 ProofBatch0009 ProofBatch0015 ProofBatch0016 ProofBatch0014 ProofBatch0013 ProofBatch0006 ProofBatch0005 ProofBatch0004.
From Galette Require Base Classical.
From Stdlib Require Setoid.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words alignment byte.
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
From Galette.cakeml.compiler.backend Require backend_common labLang stack_to_lab stackLang wordLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_word lab_to_target word_to_stack wordConvs word_depth.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps wordSem targetSem backendProps stackSem stackProps targetProps wordConvs.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof backendProof word_depthProof word_simpProof data_to_word_gcProof.
From InitE.Compilation Require StackNames Sections CompilerConfig Frontend WordPipeline Stack RawCalls StackAllocation StackRemoval FrontendWords Maximum.
From InitE.InitE Require BaselineCompiler SourceDeclarations SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel Parameters BaselineArtifactLayout SourceSemantics Challenge NatE Observations.
From Galette.cakeml.pancake.proofs Require pan_to_targetProof pan_globalsProof crep_to_loopProof loop_to_wordProof pan_to_wordProof.
From Galette.cakeml.pancake Require pan_to_word panLang.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory HeaderInstallation BitmapSeparation InstallationDomains PanInstallation ArtifactFacts NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From InitE.Guest Require HostMemory GasLimit Ast.
From InitE.Target Require RegisterNameFacts Configuration.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock consts code.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_call comp_semantics.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.pancake.semantics Require crepSem loopSem panSem panProps.
From Galette.HOL.src.string Require string.

Module QaV7.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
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
Import QaUf.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact (guest_memory_setup input ms R)].
Qed.
End QaV7.

Module QaXt.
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
End QaXt.

Module Qa2E.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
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
guest_frame_reg (asm.addr_offset ac) bitmaps QaI4.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold QaI4.guest_stack,guest_data_conf. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq.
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
End Qa2E.

Module Qa9N.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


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
End Qa9N.

Module QbcZ.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9N.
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
End QbcZ.

Module QbeY.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9N.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbcZ.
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
End QbeY.

Module QbeZ.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9N.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbcZ.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeY Qa9J QaEP QaGz QaPu.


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
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps QaI4.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps QaI4.guest_stack (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End QbeZ.

Module Qboe.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9N.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbcZ.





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
End Qboe.

Module QcgQ.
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


Import QaRo QaGA.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOD QaNH QaI4.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUf QaV7 QaMW QaXt.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9N.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbcZ.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeY Qa9J QaEP QaGz QaPu.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import QbeZ Qboe QS8 Qa9M QoZ Qak Qhx QaZ7 Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
End QcgQ.

Module QaYM.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb7u QcgP QN0 QaO QaF QG Qak QN QS8 QcgQ QoZ.
Open Scope N_scope.

Example entry_rate : valid entry_call=true.
Proof. vm_compute;reflexivity. Qed.
Definition half_native work:=native_budget_from_attempt (work/2-source_overhead).
End QaYM.

Module Qxl.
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
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalw Qaf7 QrR QagQ Q1u Qal1 QFq Qgz QtW.
Import QJ QW4 Qly QaLK.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qhg QbTZ QNZ QaYM QN0 QG Qak QS8 QoZ.
Definition attempt_entry_grade n:=1+main_body_price merkle_segment_price (n+119).
Lemma entry_shared_decls {F} ds (s t:state 64 F):
evaluate_decls s ds=Some t ->sh_memaddrs t=sh_memaddrs s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.




Local Opaque guestAst panSem.evaluate evaluate_decls.


Definition installed_attempt_score n:=half_native(attempt_entry_grade n).
End Qxl.

Module QMu.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ Qhm QN QT Qf4 QlN QafM Qalw.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qly Qlm QaF Qm3 Qaf7 Q1u Qnt Qmg Qxp.
Local Opaque guest_table evaluate.
Import Qahv Qb7s Qb0e QNZ QbOj Qly QdG QgF QcG QiU QQ Qa1 QtW QL6 Q0E QQf QFq QlN Qat QIs Qgz.
Import QcJl Qxl QG QN0 QgT QaO Qak.
Definition oversized_entry_price:=1+(startup_fine_price+1845).
Lemma entry_ffi_decls {F} ds (s t:state 64 F):
evaluate_decls s ds=Some t ->panSem.ffi t=panSem.ffi s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Import list.
Local Opaque main_body guestAst startup_fine_price.
Lemma oversized_entry_work input (s:state 64 HostMemory):mapped s ->oversized_host input s ->
Qf4.work_at s QG.entry_call oversized_entry_price.
Proof.
intros M Big r t k E Good W;unfold QG.entry_call in E,W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;cbn [extra.OPT_MMAP] in W.
unfold lookup_code in E,W;rewrite (proj1 M),entry_declaration in E,W.
cbn [LENGTH MAP ZIP List.map] in E,W.
lazymatch type of W with context[if ?test then Some (main_body,_) else None]=>destruct test eqn:Valid end;[|injection W as <-;change(1<=1+(startup_fine_price+1845));lia].
destruct(clock s=?0);[injection W as <-;change(1<=1+(startup_fine_price+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(main_body,?st)]=>set(callee:=st) in * end.
destruct(evaluate(main_body,callee)) as [res u] eqn:Run.
destruct(source_work_total statement_steps main_body callee) as [j J];rewrite J in W.
assert(NT:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(full_oversized_main input callee M Big res u j Run NT J) as B.
destruct res as [exit|];[destruct exit|];injection W as <-;change(1+(j+0)<=1+(startup_fine_price+1845));lia.
Qed.
Theorem oversized_input_work input out:1073741808<guest_input_length input ->
input_work_budget input out oversized_entry_price.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(entry_ffi_decls _ _ _ D) as Ffi.
assert(H:oversized_host input (set_clock k s0)).
{ unfold oversized_host;change(panSem.ffi(set_clock k s0)) with (panSem.ffi s0);rewrite Ffi;repeat split;[exact(entry_shared_decls _ _ _ D)|exact Big]. }
exact(oversized_entry_work input _ M H res t j E ltac:(intros ->;exact O) W).
Qed.
End QMu.

Module Qay.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Section Exclusion.
Variable marked:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint excludes_site (p:prog 64):bool:=negb(marked p) &&
match p with
|Seq a b|If _ a b=>excludes_site a && excludes_site b
|While _ b|Dec _ _ _ b=>excludes_site b
|DecCall _ _ f _ b=>allowed f && excludes_site b
|Call (Some(_,Some(_,(_,b)))) f _=>allowed f && excludes_site b
|Call _ f _=>allowed f
|_=>true end.
Definition excluded_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) || excludes_site(fst(snd(snd item))).
Lemma table_entry_ok fs f ps body sh:
forallb excluded_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold excluded_entry in Closed;cbn [fst snd] in Closed;rewrite A in Closed;exact Closed.
Qed.
Hypothesis table_closed:forallb excluded_entry(functions guestAst)=true.
Lemma guest_excluded f ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof. exact(table_entry_ok (functions guestAst) f ps body sh table_closed). Qed.
Local Opaque guestAst guest_table.
Lemma excluded_body {F} (s:state 64 F) f args b ls rt:
code s=guest_table -> entry_call s f args b ls rt ->allowed f=true ->excludes_site b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(guest_excluded f ps body sh D A).
Qed.
Local Opaque guest_table.
Lemma exclusion_step {F} p (s:state 64 F) q u:code s=guest_table ->
child_run p s q u ->excludes_site p=true ->excludes_site q=true.
Proof.
intros C Step;destruct Step;cbn [excludes_site];intros Q;
try exact Q;apply andb_true_iff in Q as [_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- eapply excluded_body;[exact C|eassumption|].
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- eapply excluded_body;[exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem excluded_reach {F} root (start:state 64 F) q u:code start=guest_table ->
excludes_site root=true ->reached root start q u ->marked q=false.
Proof.
intros C Root R;assert(Q:excludes_site q=true).
{ induction R;[exact Root|eapply exclusion_step;[exact(path_code _ _ C _ _ R)|exact H|exact IHR]]. }
destruct q;cbn [excludes_site] in Q;apply andb_true_iff in Q as [Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End Exclusion.
Definition state_init_mark (p:prog 64):=match p with
|Seq (Call (Some(Some(Global,k),None)) f _) _=>bool_decide(k=strlit "ws") && bool_decide(f=strlit "alloc")
|_=>false end.
Definition state_init_callers:=map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"state_init"].
Definition outside_state_init f:=negb(existsb(fun k=>bool_decide(f=k))state_init_callers).
Example state_init_signature:state_init_mark(function_body guestFn_state_init)=true.
Proof. reflexivity. Qed.
Example state_init_exclusions:forallb(excluded_entry state_init_mark outside_state_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qay.

Module ProtectedGlobal.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QgP.
Open Scope N_scope.
Import Qag Qcc QT.
Import Ast.
Import Qac.
Section ProtectedGlobal.
Variable key:mlstring.
Definition global_call {F} f := forall (vs:list (panSem.v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall (s t:state 64 F) r, code s=guest_table -> evaluate(pc,s)=(r,t) -> FLOOKUP(globals t) key=FLOOKUP(globals s) key.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame (p:prog 64) := match p with
| Assign Global dst _=>bool_decide(dst<>key)
| panLang.Break|panLang.Continue|ShMemStore _ _ _|ExtCall _ _ _ _ _|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| While _ b|Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call (Some(None,None)) f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> FLOOKUP(globals t) key=FLOOKUP(globals s) key.
Local Opaque guest_table evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn [elementary_global_frame] in Check;try discriminate Check;
try match type of Check with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k end;
intros st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_store in E;
repeat first [solve [injection E as <- <-;reflexivity]|
solve [injection E as <- <-;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;apply bool_decide_spec in Check;destruct (decide _);congruence]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma while_keeps_global {F} g b:@global_frame F b -> @global_frame F (While g b).
Proof. exact (@while_preserves_observation F _ (fun s=>FLOOKUP(globals s)key) g b). Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn [globals_check];try apply elementary_globals;try (intro Q;apply while_keeps_global,IHp,Q).
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IHp Check x _ _ C B) end.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IHp1 L _ _ _ C B)|].
rewrite (IHp2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 L _ _ _ C E)|exact (IHp2 R _ _ _ C E)].
- destruct o as [[[dst|][handler|]]|];try (cbn [elementary_global_frame] in Check;discriminate Check).
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];
pose proof (Env _ Check _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try destruct (negb _);injection E as <- <-;exact G.
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IHp Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.

End ProtectedGlobal.
Fixpoint routine_keeps_global key (depth:nat) (f:mlstring):bool:=
match depth with O=>false | S d=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>globals_check key (routine_keeps_global key d) p |None=>false end end.
Local Opaque guest_table evaluate.
Lemma routine_keeps_global_sound {F} key depth:@global_env key F (routine_keeps_global key depth).
Proof.
induction depth;intros f H;[discriminate H|].
cbn [routine_keeps_global] in H;destruct (FLOOKUP guest_table f) as [[args [b sh]]|] eqn:Fn;[|discriminate H].
intros vs pc ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact (globals_check_sound key _ IHdepth b H).
Qed.
End ProtectedGlobal.

Module QbOl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qaj QaC QaI Qfn QaT Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate.
Theorem charge_spent_counter {F} (s t:state 64 F) ev before amount ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists prior,gas_cell s ev 184=panSem.Word prior /\ gas_cell t ev 184=panSem.Word(prior+amount)%w /\ globals t=globals s.
Proof.
intros Ev Amt Gas E;unfold function_body in E;cbn [guestFn_charge_gas body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & u & Loaded & Body & ->).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Loaded;rewrite Gas in Loaded;injection Loaded as <-.
set (entry:=set_var (strlit "gl") (ValWord before) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Stores).
assert (G:has_word entry (strlit "gl") before /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as [Bal Cost].
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Debit & Next).
assert (Diff:eval entry (Op Sub [Var Local (strlit "gl");Var Local (strlit "amount")])=Some(ValWord(before-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof (gas_address_eval entry _ ev 64 Ev) as Slot.
destruct (stored_word _ _ _ _ _ _ Slot Diff Debit) as (_ & _ & FirstOther).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Loc & Globals).
destruct (return_after_store _ _ _ _ _ _ Next) as (y & Charge & Run).
destruct (stored_value _ _ _ _ Charge) as (val & Sum).
destruct (addition_inputs _ _ _ _ Sum) as (left & right & ReadOld & Amount & ->).
assert (EvX:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Globals;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 EvX) Sum Charge) as (_ & New & _).
assert (ReadAmount:has_word x (strlit "amount") right) by exact Amount.
unfold has_word in ReadAmount;rewrite Loc,Cost in ReadAmount;injection ReadAmount as <-.
pose proof (read_cell_word _ _ _ _ (gas_address_eval x _ ev 184 EvX) ReadOld) as Old.
pose proof (proj2(store_keeps_bindings _ _ _ _ Charge)) as Gy.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_);[injection Run as <- <-|discriminate Run].
exists left;split;[|split].
- unfold gas_cell;rewrite <-Old,FirstOther;[reflexivity|].
intro Eq;apply (proj1 (offset_equal ev 184 64 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate.
- exact New.
- change (globals y=globals s);rewrite Gy,Globals;reflexivity.
Qed.
End QbOl.

Module QaaO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QUU Qaj Qgt Qag Qac QaL Qcy Qcp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition zero_value_expr : exp 64:=panLang.RStruct (repeat (Const(n2w 0)) 4).
Definition reserve_args:list(exp 64):=[zero_value_expr;loc "gw";gas_load(strlit "ev") 64;Const(n2w 0);Const(n2w 0)].
Definition charge_reserved:=Call (Some(None,None)) (strlit "charge_gas") [RField 0 (loc "mcg")].
Definition reserve_site tail:=DecCall (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas")
reserve_args (Seq charge_reserved tail).
Definition request_site tail:=DecCall (strlit "gw") One (strlit "sat_word") [loc "gasv"] (reserve_site tail).
Definition request_mark (p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "gw")|_=>false end.
Definition reserve_tail (p:prog 64):=match find_binding (strlit "mcg") p with Some(DecCall _ _ _ _ (Seq _ tail))=>tail|_=>Skip end.
Definition reserve_path f:=let p:=function_body f in prefix_target request_mark [] p=Some(request_site(reserve_tail p)).
Example checked_reserve_paths : reserve_path guestFn_op_staticcall /\ reserve_path guestFn_op_delegatecall.
Proof. split;reflexivity. Qed.

Definition reserve_locals request left:=FEMPTY |++ List.combine
(map strlit ["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[zero_value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma reserve_lookup request left :
lookup_code guest_table (strlit "calculate_message_call_gas")
[zero_value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =
Some(function_body guestFn_calculate_message_call_gas,(reserve_locals request left,Comb[One;One])).
Proof.
unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "calculate_message_call_gas")=
Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(function_body guestFn_calculate_message_call_gas,Comb[One;One]))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context [bool_decide ?P]=>assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.

Example reserve_pure : arithmetic_body (arithmetic_function 2) (function_body guestFn_calculate_message_call_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reserve_amount {F} (s t:state 64 F) request left out :
code s=guest_table -> evaluate(function_body guestFn_calculate_message_call_gas,
set_locals (reserve_locals request left) s)=(Some(panSem.Return out),t) ->
exists child,out=panSem.RStruct[ValWord child;ValWord child] /\
w2n child=N.min (w2n request) (w2n left-w2n left/64) /\ memory_globals t=memory_globals s.
Proof.
intros C E;set (st:=set_locals (reserve_locals request left) s) in *.
destruct(calculate_message_gas_stipend st t left request out C eq_refl eq_refl eq_refl eq_refl E) as
(stipend & _ & Zero & child & -> & Clamp).
rewrite (Zero eq_refl),(proj1 WORD_ADD_0).
exists child;split;[reflexivity|split;[exact Clamp|]].
exact(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ reserve_pure st t _ C E).
Qed.
End QaaO.

Module Qbbu.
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
Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.

Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qda Qau.
Local Opaque evaluate.
Import Qag Qlc QaFo QUU Qdj QhS.
Import QbgR.



Definition value_premium value : N:=if bool_decide(value=zero_value) then 0 else 9000.
End Qbbu.

Module QbE7.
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
Import QT QN QU Qlm Qng QQ QBi QyT QaZ Qa1 Qm3 Qmg QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD5 Qli Qhx QtE Qq0 QrA Qvi QbV.

Import QvQ QcG QrL QrR QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qda Qau.
Local Opaque evaluate.
Import Qag Qlc QaFo QUU Qdj QhS.
Import QbgR Q0W.
Import Qbn Qbbu.
Lemma regular_slot_defined {F} (s t:state 64 F) rv :
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
exists ev before,FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) /\
memory s (ev+n2w 64)%w=panSem.Word before /\ eval s (gas_load (strlit "ev") 64)=Some(ValWord before).
Proof.
intro Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (gl & u & Read & _).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Read.
destruct (FLOOKUP (globals s) (strlit "ev")) as [[[ev]|fs|tag fs]|] eqn:E;
try solve [unfold gas_load,gas_addr in Read;cbn [eval extra.OPT_MMAP] in Read;rewrite E in Read;discriminate Read].
exists ev;destruct (memory s (ev+n2w 64)%w) as [before] eqn:B;exists before;split;[reflexivity|split;[reflexivity|]].
unfold gas_load in *;cbn [eval] in *;rewrite (gas_address_eval s _ ev 64 E) in *;cbn [ValWord] in *.
destruct (is_wf_shape _ _) in *;try discriminate Read;unfold mem_load in *;cbn [mem_load_f] in *.
destruct (classical_dec _) in *;try discriminate Read;rewrite B;reflexivity.
Qed.





Import QbO Qpo.
End QbE7.

Module Qbu.
Import Base Classical.
Import panLang.
Import panSem.
Import QaL QJ QaF QaO QgT.
Open Scope N_scope.

Fixpoint before_mark (mark:prog 64->bool) (p:prog 64):prog 64:=
if mark p then Skip else match p with
| Dec k sh e b=>Dec k sh e (before_mark mark b)
| Seq a b=>Seq a (before_mark mark b)
| DecCall k sh f args b=>DecCall k sh f args (before_mark mark b)
| _=>p end.

Lemma before_target mark p:mark p=true -> before_mark mark p=Skip.
Proof. destruct p;intro H;cbn [before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
 
Theorem prefix_work_split {F} mark target (u:state 64 F) p s :
caller_path mark target u p s ->
forall total suffix, source_work statement_steps p s=Some total ->
source_work statement_steps target u=Some suffix ->
exists t prefix,evaluate(before_mark mark p,s)=(None,t) /\
source_work statement_steps (before_mark mark p) s=Some prefix /\ total+1=prefix+suffix.
Proof.
intro Path;induction Path as [On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|
k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros total suffix W S.
- rewrite (before_target _ _ On);exists u,1;split;[rewrite evaluate_eqn;reflexivity|].
split;[rewrite source_work_unfold;reflexivity|rewrite W in S;injection S as <-;lia].
- cbn [before_mark];rewrite Off.
assert (Test:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact Sh).
destruct(source_work_total statement_steps b (set_var k v s)) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite V,Test,<-source_work_unfold in W.
change (prefix_grade (statement_steps(Dec k sh e b)) (source_work statement_steps b (set_var k v s))=Some total) in W.
rewrite J in W;injection W as <-.
eexists _,(statement_steps(Dec k sh e b)+h);split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite V,Test;unfold set_var in Run;rewrite Run;reflexivity.
+ split;[rewrite source_work_unfold;cbn [work_layer];rewrite V,Test,<-source_work_unfold;
change (prefix_grade (statement_steps(Dec k sh e b)) (source_work statement_steps (before_mark mark b) (set_var k v s))=Some(statement_steps(Dec k sh e b)+h));rewrite H;reflexivity|lia].
- cbn [before_mark];rewrite Off.
destruct(source_work_total statement_steps a s) as (i & I).
destruct(source_work_total statement_steps b mid) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
exists t,(1+(i+h));split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact Run.
+ rewrite source_work_unfold in W|-*;cbn [work_layer] in W|-*;rewrite A,<-!source_work_unfold,I in W|-*.
rewrite J in W;rewrite H;injection W as <-;change (Some (1+(i+h))=Some (1+(i+h)) /\ 1+(i+j)+1=1+(i+h)+suffix);split;[reflexivity|lia].
- cbn [before_mark];rewrite Off.
destruct Entry as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
assert (Shapes:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
set (entry:=set_locals ls (dec_clock s)) in *;set (cont:=set_var k v (set_locals(locals s) mid)) in *.
destruct(source_work_total statement_steps pc entry) as (i & I).
destruct(source_work_total statement_steps q cont) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
set (local:=statement_steps(DecCall k sh f args q)).
eexists _,(local+(i+h));split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Clock,fix_clock_evaluate;fold entry;rewrite Call,Shapes;fold cont;rewrite Run;reflexivity.
+ rewrite source_work_unfold in W|-*;cbn [work_layer] in W|-*;unfold call_work in W|-*;
rewrite Args,Look,Clock in W|-*;fold entry in W|-*;rewrite Call,Shapes,I in W|-*;fold cont in W|-*;rewrite J in W;rewrite H;injection W as <-.
change (Some(local+(i+h))=Some(local+(i+h)) /\ local+(i+j)+1=local+(i+h)+suffix);split;[reflexivity|lia].
Qed.
End Qbu.

Module Q0f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qao Qa5 Qcy QaL QJ QU QaT QgY QT QN QY Qcp.
Open Scope N_scope.

Definition returned_gas off : exp 64 := panLang.Load One (increment (strlit "out") (n2w off)).
Definition gross_used := sub (sub (loc "gas") (returned_gas 0)) (returned_gas 56).
Definition gross_tail := match declaration_named (strlit "used_before_refund") tx_body with
| Some(Dec _ _ _ tail)=>tail | _=>Skip end.
Definition gross_decl := Dec (strlit "used_before_refund") One gross_used gross_tail.









Import QZP Qb7r Qat.






 
End Q0f.

Module QeC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QaL Qa5 QJ Qao Q0f Qcy QU QT QN QaT QY QgY QqM QaF QaO.
Open Scope N_scope.
Definition transaction_prefix:=before_mark process_message_binding tx_body.
Example transaction_message_path:prefix_target process_message_binding [] tx_body=Some invoke_message.
Proof. reflexivity. Qed.
Example message_settlement_site:message_continuation=gross_decl.
Proof. reflexivity. Qed.




Lemma returned_bind_has_clock {F} key sh f args q (s t:state 64 F) ret :
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) -> clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate].
rewrite Z in E;discriminate.
Qed.
Lemma returned_continuation_reached {F} key sh f args q root (start s t:state 64 F) out vs body ls rt v z :
reached root start (DecCall key sh f args q) s ->
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code(code s) f vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
reached root start q (set_var key v (set_locals(locals s) z)).
Proof.
intros R E Args Look Call;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as
(vs' & b & l & r & val & mid & last & A & L & _ & Run & Cont & _).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-.
rewrite Call in Run;injection Run as <- <-;exact Cont.
Qed.
 
End QeC.

Module Qaae.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QUU Qaj QhS Qac Qag QaL QJ Qaa Qa5 Qbn QbE7 QY Qcp QaT QbgR.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qat Qdj QeC.
Import asm.
Import Qfn Qda Qau.
Definition access_need tail:=DecCall (strlit "need") One (strlit "add_sat") [fee_local "access_cost";RField 0 (fee_local "x")]
(Seq (panLang.Call(Some(None,None))(strlit "charge_gas")[fee_local "need"]) tail).
Definition switch_access:=If (Cmp Equal (fee_local "warm") (panLang.Const(n2w 0)))
(panLang.Assign Local (strlit "access_cost") (panLang.Const(n2w 3000))) panLang.Skip.
Definition access_region tail:=Dec (strlit "access_cost") One (panLang.Const(n2w 100)) (Seq switch_access (access_need tail)).
Definition access_mark (p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "access_cost")|_=>false end.
Definition after_access p:=match find_binding (strlit "need") p with Some(DecCall _ _ _ _ (Seq _ tail))=>tail|_=>panLang.Skip end.











Definition access_debit {F} (p:prog 64) (origin paid next:state 64 F) out before after fee:Prop :=
exists (entry last:state 64 F) ev rv,
reached p origin (function_body guestFn_charge_gas) entry /\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) /\ gas_cell entry ev 64=panSem.Word before /\
has_word entry (strlit "amount") fee /\ evaluate(function_body guestFn_charge_gas,entry)=(Some(panSem.Return rv),paid) /\
gas_cell paid ev 64=panSem.Word after /\ w2n after+w2n fee=w2n before /\ 100<=w2n fee /\
memory_globals next=memory_globals paid /\ evaluate(after_access p,next)=(Some(panSem.Return out),last).
End Qaae.

Module Qaen.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QUU Qaj QhS Qgt Qac Qag QaL QJ Qa5 Qbn QbE7 Qcy QaC QY Qhf Qcp QaT Q0W QbgR Qa6 QaI.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbOl Qat QaaO Qdj QbO Qpo.






Import asm.
Definition cancel_reservation :=
panLang.Store (gas_addr (strlit "ev") 184) (Op Sub [gas_load(strlit "ev") 184;RField 1 (loc "mcg")]).
Definition after_reserve p := match reserve_tail p with Seq _ q=>q|_=>panLang.Skip end.



Lemma subtraction_value {F} (s:state 64 F) x y v : eval s (Op Sub [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ v=ValWord(a-b)%w.
Proof.
cbn [eval OPT_MMAP];destruct (eval s x) as [[[a]|xs|nm xs]|],(eval s y) as [[[b]|ys|nm' ys]|];try discriminate.
intros [= <-];exists a,b;auto.
Qed.
End Qaen.

Module Qak2.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaae QaaO Qaen Qbu QaL QaF QaO QJ QT QN QQ QgF QdG QrL QJy.
Open Scope N_scope.

Definition after_fee_mark (p:prog 64):=match p with
| Seq (If _ (Call _ f _) Skip) _=>bool_decide(f=strlit "warm_address")
| _=>false end.
Definition priced_access_prefix f:=before_mark after_fee_mark (function_body f).
Definition prefix_price f:=normal_quote (normal_lookup hash_precompile_table) (priced_access_prefix f).
Definition access_cut f:=let p:=function_body f in prefix_target after_fee_mark [] p=Some(after_access p).






Definition access_prefix_cap:=793210000270723822281.
End Qak2.

Module QblD.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QJ Qaa Qa5 Qaj QN QT QU QY QbOl QaaO Qaae Qaen Qag Qac.
Open Scope N_scope.

Definition gas_balance {F} (s:state 64 F) ev v:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 64=panSem.Word v.






Fixpoint straight_gas (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| panLang.Skip=>true
| Seq a b|If _ a b=>straight_gas allow a && straight_gas allow b
| Call (Some(None,None)) f _=>allow f
| _=>false end.


Local Opaque evaluate guest_table.



Fixpoint prefix_gas (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=
if mark p then true else match p with
| Dec _ _ _ q=>prefix_gas mark allow q
| Seq a b=>straight_gas allow a && prefix_gas mark allow b
| DecCall _ _ f _ q=>allow f && prefix_gas mark allow q
| _=>false end.



Import Qgt QbE7 QhS QaM Qak2 Qbn Qat QaI QbOl Qdj Qcy.






Definition middle_calls (f:mlstring):bool:=existsb (fun x=>bool_decide (x=f))
(List.map strlit ["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of"]).













Definition reservation_observed {F} f (next:state 64 F) out (before after fee:word 64):=
exists (site rest final:state 64 F) ev request child saved,
gas_balance next ev after /\ has_word site (strlit "gw") request /\
gas_cell rest ev 64=panSem.Word saved /\
FLOOKUP(locals rest)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\
evaluate(after_reserve(function_body f),rest)=(Some(panSem.Return out),final) /\
w2n fee+w2n saved+w2n child<=w2n before.
End QblD.

Module QbG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf ProtectedGlobal QblD QN QT Qjg Qnd QJ Qa5 Qaj QU.
Open Scope N_scope.

Fixpoint misses_words (protected dst:word 64) (ws:list(word_lab 64)):Prop:=
match ws with []=>True|_::rest=>protected<>dst /\ misses_words protected (dst+byte.bytes_in_word)%w rest end.
Lemma misses_words_sound protected dst ws dm m m':
misses_words protected dst ws ->mem_stores dst ws dm m=Some m' ->m' protected=m protected.
Proof.
revert dst m;induction ws as [|w ws IH];intros dst m Sep E;cbn [mem_stores] in E.
- injection E as <-;reflexivity.
- destruct Sep as [Here Tail];unfold mem_store in E;destruct(classical_dec _) in E;[|discriminate].
rewrite(IH _ _ Tail E),combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition table_writes_separate {F} root (start:state 64 F) addr:=
(forall e value s dst v,reached root start (Store e value) s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst (flatten v)) /\
(forall e value s dst,reached root start (StoreByte e value) s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).
Definition table_leaf (p:prog 64):=match p with StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Definition table_writes (_ _:exp 64):=true.
Local Opaque evaluate guest_table.
Lemma separated_stores {F} root (start:state 64 F) addr:table_writes_separate root start addr ->
(forall p,table_leaf p=true ->preserves_cell root start addr p) /\
(forall a e,table_writes a e=true ->preserves_cell root start addr (Store a e)).
Proof.
intros [Words Bytes];split.
- intros p Check;destruct p;cbn [table_leaf] in Check;try discriminate Check;
intros s t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;try solve [injection E as <- <-;reflexivity].
destruct(eval s e) as [[[dst]| | ]|] eqn:A;try solve [injection E as <- <-;reflexivity].
destruct(eval s e0) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
pose proof(Bytes _ _ _ _ R A) as Sep.
unfold mem_store_byte in E;destruct(memory s _) as [old];destruct(classical_dec _) in E;injection E as <- <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
- intros a e _ s t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[dst]| | ]|] eqn:A;try solve [injection E as <- <-;reflexivity].
destruct(eval s e) as [v|] eqn:V;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _) as [m|] eqn:P;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Words _ _ _ _ _ R A V) P).
Qed.
Fixpoint table_routine (depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>effect_body table_leaf table_writes (table_routine d) p|None=>false end end.
Lemma table_routine_sound {F} root (start:state 64 F) addr d:
code start=guest_table ->table_writes_separate root start addr ->cell_calls root start addr (table_routine d).
Proof.
intros Code Layout;destruct(separated_stores _ _ _ Layout) as [Leaf Words].
induction d as [|d IH];intros f vs p ls rt Safe L;cbn [table_routine] in Safe;
destruct(bool_decide(f=strlit "trap_with")) eqn:Trap.
1,3: apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite trap_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate];intros s t r R Run;rewrite(trap_memory _ _ _ Run);reflexivity.
- discriminate Safe.
- destruct(FLOOKUP guest_table f) as [[args [b sh]]|] eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(checked_effect_body _ _ _ Code _ _ _ IH Leaf Words _ Safe).
Qed.
End QbG.

Module Qbo.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qnd.
Open Scope N_scope.

Fixpoint checked_writes (p:prog 64):bool:=match p with
| Store32 _ _=>false
| ExtCall _ _ _ _ (Const n)=>bool_decide(n=n2w 0)
| ExtCall _ _ _ _ _=>false
| Seq a b|If _ a b=>checked_writes a && checked_writes b
| While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b)))) _ _=>checked_writes b
| _=>true end.
Definition checked_function (item:funname*(list(varname*shape)*(prog 64*shape))):=checked_writes (fst(snd(snd item))).
Example checked_guest_writes:List.forallb checked_function (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_fun_lookup name args p rt:FLOOKUP guest_table name=Some(args,(p,rt)) ->checked_writes p=true.
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
pose proof checked_guest_writes as H;rewrite List.forallb_forall in H;exact(H _ L).
Qed.
Local Opaque guest_table evaluate.
Lemma checked_callee {F} (s:state 64 F) f args p ls sh:code s=guest_table ->entry_call s f args p ls sh ->checked_writes p=true.
Proof.
intros C (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[xs [b rt]]|] eqn:B;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(checked_fun_lookup _ _ _ _ B).
Qed.

Lemma child_decreases {F} p (s:state 64 F) q u:child_run p s q u ->eval_lt (q,u) (p,s).
Proof.
intro H;destruct H;unfold eval_lt;cbn [fst snd psize].
all:try match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (? & _ & _ & ?) end.
all:try match goal with E:evaluate(_,_) = (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E) end.
all:cbn [set_var set_locals locals set_clock dec_clock clock] in *;try lia.
destruct(negb _);cbn [psize];lia.
Qed.

Lemma checked_child {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->checked_writes p=true ->checked_writes q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;try solve [eapply checked_callee;eassumption].
all:cbn [checked_writes] in Q;apply Bool.andb_true_iff in Q as [A B];try assumption.
destruct(negb _);assumption.
Qed.

Lemma shared_read_memory {F} op vk k a:@keeps_memory F (ShMemLoad op vk k a).
Proof.
intros s t r E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(lookup_kvar vk k s) as [[[old]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;destruct vk;reflexivity.
Qed.

Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:table_writes_separate root start addr.
Lemma run_memory_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1 (separated_stores _ _ _ Layout) cmd eq_refl _ _ _ Reach E) end|
exact(proj2 (separated_stores _ _ _ Layout) _ _ eq_refl _ _ _ Reach E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact D.
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
End Footprint.

Lemma reached_checked {F} root (start:state 64 F) p s:
code start=guest_table ->checked_writes root=true ->reached root start p s ->checked_writes p=true.
Proof.
intros C Q Path;induction Path;[exact Q|exact(checked_child _ _ _ _ H (path_code _ _ C _ _ Path) IHPath)].
Qed.

Theorem reached_memory_cell {F} root (start:state 64 F) addr p s:
code start=guest_table ->checked_writes root=true ->table_writes_separate root start addr ->
reached root start p s ->memory s addr=memory start addr.
Proof.
intros C Q L Path;induction Path;[reflexivity|].
rewrite <-IHPath;pose proof(reached_checked _ _ _ _ C Q Path) as Safe.
destruct H;try reflexivity.
- exact(run_memory_cell _ _ _ C L (p,s) (reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _)) (proj1(proj1(Bool.andb_true_iff _ _) Safe)) _ _ H).
- exact(run_memory_cell _ _ _ C L (p,dec_clock s) (reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ H H0 H1)) Safe _ _ H2).
- pose proof(reached_child _ _ _ _ _ _ Path (called_run _ _ _ _ _ _ _ H)) as Call.
exact(run_memory_cell _ _ _ C L (_,_) Call (checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ Path) H) _ _ H0).
- pose proof(reached_child _ _ _ _ _ _ Path (bound_run _ _ _ _ _ _ _ _ _ H)) as Call.
exact(run_memory_cell _ _ _ C L (_,_) Call (checked_callee _ _ _ _ _ _ (path_code _ _ C _ _ Path) H) _ _ H0).
Qed.
End Qbo.

Module Qah.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Section ClosedGlobal.
Variable key:mlstring.
Variable allow:funname->bool.
Definition destination_ok (dst:option(varkind*varname)):=match dst with
|Some(Global,k)=>bool_decide(k<>key)|_=>true end.
Fixpoint keeps_key (p:prog 64):bool:=match p with
| Seq a b|If _ a b=>keeps_key a && keeps_key b
| While _ b|Dec _ _ _ b=>keeps_key b
| DecCall _ _ f _ b=>allow f && keeps_key b
| Call kind f _=>allow f && match kind with
|Some(dst,h)=>destination_ok dst && match h with Some(_,(_,b))=>keeps_key b|None=>true end
|None=>true end
| Primitive _ _ _|ShMemLoad _ Local _ _=>true
| _=>elementary_global_frame key p end.
Definition entry_ok (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allow(fst item)) || keeps_key(fst(snd(snd item))).
Lemma lookup_entry_ok fs f xs b rt:
List.forallb entry_ok fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof.
intros T B A;rewrite FLOOKUP_FUPDATE_LIST in B;destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate B].
injection B as ->;apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite List.forallb_forall in T;specialize(T _ H);unfold entry_ok in T;cbn [fst snd] in T;rewrite A in T;exact T.
Qed.
Lemma lookup_guest_entry f xs b rt:
List.forallb entry_ok (functions guestAst)=true ->FLOOKUP guest_table f=Some(xs,(b,rt)) ->allow f=true ->keeps_key b=true.
Proof. exact(lookup_entry_ok (functions guestAst) f xs b rt). Qed.
Local Opaque guestAst guest_table.
Hypothesis closed:List.forallb entry_ok(functions guestAst)=true.
Lemma allowed_callee {F} (s:state 64 F) f args p ls sh:
code s=guest_table ->entry_call s f args p ls sh ->allow f=true ->keeps_key p=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[xs [b rt]]|] eqn:B;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(lookup_guest_entry f xs b rt closed B A).
Qed.
Local Opaque guest_table evaluate.
Lemma child_keeps_key {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->keeps_key p=true ->keeps_key q=true.
Proof.
intros Step C Q;destruct Step;try exact Q;cbn [keeps_key] in Q;apply Bool.andb_true_iff in Q as [A B];try assumption;try solve[eapply allowed_callee;eassumption].
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.
Lemma run_keeps_key {F} (x:prog 64*state 64 F): code(snd x)=guest_table ->keeps_key(fst x)=true ->
forall r t,evaluate x=(r,t) -> FLOOKUP(globals t)key=FLOOKUP(globals(snd x))key.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q r t E.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) -> FLOOKUP(globals v)key=FLOOKUP(globals u)key).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root p st) Step)) (child_keeps_key _ _ _ _ Step Cs Q)). }
clear IH;destruct p;try solve [exact(elementary_globals key _ Q _ _ _ Cs E)|discriminate Q].
all:try lazymatch type of E with evaluate(ShMemLoad ?op ?vk ?k ?a,_)=_=>destruct vk;[rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval st a) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity];
destruct(lookup_kvar Local k st) as [[[old]| | ]|];try solve[injection E as <- <-;reflexivity];
unfold sh_mem_load in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;reflexivity|discriminate Q] end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [destruct(OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;try exact D.
destruct k;[exact D|]. cbn [keeps_key destination_ok] in Q;apply Bool.andb_true_iff in Q as [_ H];apply Bool.andb_true_iff in H as [Ne _];apply bool_decide_spec in Ne.
cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|Diff];try exact D;exfalso;apply Ne;first [exact Eq|symmetry;exact Eq].
+ destruct o as [[dst [[label [binding body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
Theorem reached_keeps_key {F} root (start:state 64 F) p s:
code start=guest_table ->keeps_key root=true ->reached root start p s ->
keeps_key p=true /\ FLOOKUP(globals s)key=FLOOKUP(globals start)key.
Proof.
intros C Good Path;induction Path;[auto|].
destruct IHPath as [Safe At];pose proof(path_code _ _ C _ _ Path) as Cs.
split;[exact(child_keeps_key _ _ _ _ H Cs Safe)|rewrite <-At].
destruct H;try reflexivity.
- exact(run_keeps_key (p,s) Cs (proj1(proj1(Bool.andb_true_iff _ _) Safe)) _ _ H).
- exact(run_keeps_key (p,dec_clock s) Cs Safe _ _ H2).
- pose proof(child_keeps_key _ _ _ _ (called_run _ _ _ _ _ _ _ H) Cs Safe) as B.
exact(run_keeps_key (_,set_locals ls(dec_clock s)) Cs B _ _ H0).
- pose proof(child_keeps_key _ _ _ _ (bound_run _ _ _ _ _ _ _ _ _ H) Cs Safe) as B.
exact(run_keeps_key (_,set_locals ls(dec_clock s)) Cs B _ _ H0).
Qed.
End ClosedGlobal.
End Qah.

Module QaW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QgP.
Open Scope N_scope.
Import Qag Qcc QT.
Import Ast.
Import Qac.
Import ProtectedGlobal.
Section CallGlobals.
Variable key:mlstring.
Context {F:Type}.
Fixpoint call_global_check (key:mlstring) (allow:mlstring->bool) (p:prog 64):bool:=
match p with
| Seq a b|If _ a b=>call_global_check key allow a && call_global_check key allow b
| Dec _ _ _ b|While _ b=>call_global_check key allow b
| DecCall _ _ f _ b=>allow f && call_global_check key allow b
| Call (Some(Some(Global,_),_)) _ _=>false
| Call (Some(_,Some(_,(_,b)))) f _=>allow f && call_global_check key allow b
| Call _ f _=>allow f
| Primitive _ _ _=>true| _=>elementary_global_frame key p end.
Local Opaque evaluate guest_table.

Lemma full_call_globals kind name args allow:@global_env key F allow ->
(match kind with Some(Some(Global,_),_)=>false|Some(_,Some(_,(_,b)))=>allow name && call_global_check key allow b|_=>allow name end)=true ->
(forall dst tag k b,kind=Some(dst,Some(tag,(k,b))) ->call_global_check key allow b=true ->@global_frame key F b) ->
@global_frame key F (Call kind name args).
Proof.
intros Env Check Handler s t r C E.
assert(A:allow name=true) by (destruct kind as [[[ [k nm]|] [ [tag [x body]]|]]|];try destruct k;try discriminate Check;try apply Bool.andb_true_iff in Check;tauto).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[p [ls rt]]|] eqn:Look;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_)) as [o u] eqn:Run;pose proof(Env _ A _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ C Run) as G.
destruct o as [[| | | |val|tag exn|event]|];try solve [injection E as <- <-;exact G].
- destruct(negb _) in E;[injection E as <- <-;exact G|].
destruct kind as [[[ [k nm]|] handler]|];try solve [injection E as <- <-;exact G].
destruct k;[destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;exact G|discriminate Check].
- destruct kind as [[dst [[label [k body]]|]]|];try solve [injection E as <- <-;exact G].
destruct(bool_decide(tag=label));[|injection E as <- <-;exact G].
destruct(FLOOKUP(eshapes s)tag);[|injection E as <- <-;exact G].
destruct(_ && _)%bool in E;[|injection E as <- <-;exact G].
assert(B:call_global_check key allow body=true) by (destruct dst as [[vk nm]|];try destruct vk;try discriminate Check;apply Bool.andb_true_iff in Check;tauto).
lazymatch type of E with evaluate(_,?entry)=_=>exact(eq_trans (Handler _ _ _ _ eq_refl B entry t r (eq_trans (evaluate_code_invariant _ _ _ _ Run) C) E) G) end.
Qed.
Lemma full_globals_sound allow:@global_env key F allow ->forall p,call_global_check key allow p=true ->@global_frame key F p.
Proof.
intro Env;fix IH 1;intro p;destruct p;try solve [apply elementary_globals|intros Q;apply while_keeps_global,IH,Q].
all:try lazymatch goal with |- _ ->global_frame _ (Call ?kind ?name ?args)=>
intros Q;refine(full_call_globals kind name args allow Env _ _);[exact Q|];
destruct kind as [[dst [[tag [k body]]|]]|];intros d tag' k' b Eq B;
[injection Eq as _ _ _ <-;exact(IH body B)|discriminate Eq|discriminate Eq] end.
all:cbn [call_global_check];intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IH p Check x _ _ C B) end.
- destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IH p1 L _ _ _ C B)|].
rewrite (IH p2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IH p1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IH p1 L _ _ _ C E)|exact (IH p2 R _ _ _ C E)].
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IH p Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.
End CallGlobals.
Fixpoint preserves_key (key:mlstring) (depth:nat) f:=match depth with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>call_global_check key (preserves_key key d) p|None=>false end end.
Local Opaque guest_table evaluate.
Lemma preserves_key_sound {F} key d:@global_env key F (preserves_key key d).
Proof.
induction d as [|d IH];intros f Q;[discriminate Q|].
cbn [preserves_key] in Q;destruct(FLOOKUP guest_table f) as [[params [b sh]]|] eqn:D;[|discriminate Q].
intros vs p ls rt L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(full_globals_sound key _ IH _ Q).
Qed.
Example checked_open_helpers:forallb (preserves_key(strlit "cur_cont") 12)
(List.map strlit ["frame_new";"scratch_alloc";"memzero"])=true.
Proof. vm_compute;reflexivity. Qed.

Import QaZ QcY Qaq QaT QaI QY.
Lemma open_helper {F} f:List.In f (List.map strlit ["frame_new";"scratch_alloc";"memzero"]) ->
@global_call (strlit "cur_cont") F f.
Proof. intro H;apply(preserves_key_sound _ 12);pose proof checked_open_helpers as Q;apply forallb_forall with (x:=f) in Q;auto. Qed.
Lemma open_saved_binding {F} (s t:state 64 F) key f args tail ret prev:
code s=guest_table ->@global_call (strlit "cur_cont") F f ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists w (entry last:state 64 F),locals entry=locals s |+ (key,ValWord w) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord prev) /\code entry=guest_table /\
evaluate(tail,entry)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals t=globals last.
Proof.
intros Code Global Cont E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];try discriminate E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:Look;try discriminate E.
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u] eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct (_ && _)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as [OneVal _];apply bool_decide_spec in OneVal.
destruct v as [[w]|fs|name fs];try discriminate OneVal.
destruct (evaluate(tail,_)) as [o last] eqn:Tail;injection E as -> <-.
exists w,(set_var key (ValWord w) (set_locals (locals s) u)),last.
split;[reflexivity|];rewrite Code in Look;pose proof(Global _ _ _ _ Look (set_locals ls (dec_clock s)) _ _ Code Call) as G.
split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev));rewrite G;exact Cont|].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) Code)|auto].
Qed.
Theorem frame_open_saved_link {F} (s t:state 64 F) parent prev kind msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->has_word s (strlit "kind") kind ->has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\frame_link t rec parent prev kind msg.
Proof.
intros Code Ev Cont K M E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & z & Parent & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Parent;rewrite Ev in Parent;injection Parent as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set (start:=st) in * end.
destruct (open_saved_binding start z _ (strlit "frame_new") _ _ _ prev Code (open_helper (strlit "frame_new") ltac:(cbn;auto)) Cont Body) as (child & u & v & Lu & Cu & CodeU & Call & Mv & Gv).
destruct (open_saved_binding _ _ _ (strlit "scratch_alloc") _ _ _ prev CodeU (open_helper (strlit "scratch_alloc") ltac:(cbn;auto)) Cu Call) as (rec & a & b & La & Ca & CodeA & Clear & Mb & Gb).
rewrite evaluate_eqn in Clear;cbn [evaluate_body] in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context [evaluate(?p,a)]=>destruct (evaluate(p,a)) as [[r|] d] eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact (frame_statement_exit p eq_refl _ _ _ Zero) end. }
destruct (discard_done _ _ _ _ Zero) as (Ld & _).
assert(Current:FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord prev)).
{ lazymatch type of Zero with evaluate(?p,_)=_=>assert(Check:ProtectedGlobal.globals_check (strlit "cur_cont") (preserves_key (strlit "cur_cont") 12) p=true) by (vm_compute;reflexivity);
pose proof(ProtectedGlobal.globals_check_sound (strlit "cur_cont") (preserves_key (strlit "cur_cont") 12)
(preserves_key_sound _ _) p Check a d None CodeA Zero) as G end.
rewrite G;exact Ca. }
assert (D:forall key,FLOOKUP (locals d) key=FLOOKUP (((locals start |+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec))) key)
by (intro key;rewrite Ld,La,Lu;reflexivity).
destruct (install_continuation_return d b rec parent prev child kind msg ret) as (-> & EvB & RecB & Link);
try exact Current;try exact Clear;
try solve [unfold has_word;rewrite D;unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first [reflexivity|exact K|exact M]].
exists child,rec;split;[reflexivity|];cbn [set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold frame_link,gas_cell in *;cbn [set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End QaW.

Module QnS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qah QN QbG QT.
Open Scope N_scope.
Import QaW ProtectedGlobal Qax Qaf.
Local Opaque evaluate guest_table.
Fixpoint no_throw_leaf(p:prog 64):bool:=match p with
|Assign _ _ _|panLang.Return _|Skip=>true
|Seq x y|If _ x y=>no_throw_leaf x && no_throw_leaf y
|Dec _ _ _ x=>no_throw_leaf x
|_=>false end.
Lemma no_throw_checked {F} p:no_throw_leaf p=true ->forall(st t:state 64 F) tag thrown,evaluate(p,st)<>(Some(Exception tag thrown),t).
Proof.
induction p;cbn [no_throw_leaf];try discriminate;intros Q st t tag thrown E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:try solve[discriminate|destruct(eval st e);try discriminate;destruct(_<=?_);discriminate|destruct(eval st e);try discriminate;destruct(is_valid_value _ _ _ _);discriminate].
- destruct(eval st e) as [x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(IHp Q _ _ _ _ B).
- apply Bool.andb_true_iff in Q as [A B];rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st)) as [[r|] u] eqn:R;[injection E as -> _;exact(IHp1 A _ _ _ _ R)|exact(IHp2 B _ _ _ _ E)].
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try discriminate;destruct(negb _);[exact(IHp1 A _ _ _ _ E)|exact(IHp2 B _ _ _ _ E)].
Qed.
Definition full_key k p:=call_global_check k (preserves_key k 2) p.
Lemma full_key_kept {F} k p:full_key k p=true ->@global_frame k F p.
Proof. apply(full_globals_sound k _ (preserves_key_sound k 2)). Qed.
Local Opaque full_key no_throw_leaf.
Definition exception_frame {F} k p:=forall (st t:state 64 F) tag val,code st=guest_table ->evaluate(p,st)=(Some(Exception tag val),t) ->
FLOOKUP(globals t)k=FLOOKUP(globals st)k.
Lemma checked_base_frame {F} k p:(no_throw_leaf p ||full_key k p)%bool=true ->@exception_frame F k p.
Proof.
intros OK st t tag val C E;apply Bool.orb_true_iff in OK as [No|Keep].
- exfalso;exact(@no_throw_checked F p No st t tag val E).
- exact(@full_key_kept F k p Keep st t _ C E).
Qed.
Fixpoint before_exception (fuel:nat) k (p:prog 64):bool:=
if no_throw_leaf p || full_key k p then true else match fuel with
| O=>false
| S remaining=>match p with Dec _ _ _ b=>before_exception remaining k b
|Seq a b=>full_key k a && before_exception remaining k b|_=>false end end.
Lemma before_exception_sound {F} fuel k p:before_exception fuel k p=true ->@exception_frame F k p.
Proof.
revert p. induction fuel as [|d IH].
- intro p. cbn [before_exception]. destruct(no_throw_leaf p ||full_key k p)%bool eqn:Base.
+ intro Q;exact(@checked_base_frame F k p Base).
+ intros Q;discriminate Q.
- intro p. cbn [before_exception]. destruct(no_throw_leaf p ||full_key k p)%bool eqn:Base.
+ intro Q;exact(@checked_base_frame F k p Base).
+
destruct p;try solve[intros H;discriminate H].
* intros Q st t tag val C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> <-;exact(IH p Q (set_var m x st) u tag val C B).
* intros Q st t tag val C E;apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[r|] u] eqn:R;pose proof(full_key_kept k _ A st u _ C R) as G;[injection E as -> <-;exact G|].
rewrite(IH p2 B u t tag val (eq_trans(evaluate_code_invariant _ _ _ _ R) C) E);exact G.
Qed.
Definition arena_fields:=map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Definition arena_functions:=map strlit ["mem_init";"alloc";"heap_release";"scratch_alloc";"scratch_release";"frame_mem_alloc";"frame_mem_release"].
Definition exception_fields f:=match FLOOKUP guest_table f with Some(_, (p,_))=>forallb(fun k=>before_exception 8 k p)arena_fields|None=>false end.
Example writer_exceptions_checked:forallb exception_fields arena_functions=true.
Proof. vm_compute;reflexivity. Qed.
Theorem writer_exception_arenas {F} (st t:state 64 F) f ps p rt tag x:
List.In f arena_functions ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code st=guest_table ->guest_arenas st ->
evaluate(p,st)=(Some(Exception tag x),t) ->guest_arenas t.
Proof.
intros I L C (hp & fp & sp & (Hp & Fp & Sp) & Order) E.
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f) in All;[|exact I].
unfold exception_fields in All;rewrite L in All;rewrite forallb_forall in All.
assert(Kept:forall k,List.In k arena_fields ->FLOOKUP(globals t)k=FLOOKUP(globals st)k)
by(intros k In;exact(before_exception_sound 8 k p (All k In) st t tag x C E)).
exists hp,fp,sp;split;[unfold arena_pointers;rewrite !Kept by (cbv [arena_fields List.map List.In];tauto);auto|exact Order].
Qed.
End QnS.

Module MessageFields.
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
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Definition local_arg name : exp 64:=Var Local(strlit name).
Definition parent_load off:exp 64:=panLang.Load One (QU.increment (strlit "pm") (n2w off)).
Definition first_fields:list (N*exp 64):=[(0,parent_load 0);(8,parent_load 8);(16,local_arg "caller");(24,local_arg "target");(32,local_arg "current_target")].
Definition payload_fields:list (N*exp 64):=[(88,local_arg "data");(96,local_arg "data_n");(104,local_arg "code_address");(112,local_arg "code");(120,local_arg "code_n")].
Fixpoint write_fields (fields:list(N*exp 64)) (tail:prog 64):=
match fields with []=>tail|(k,e)::rest=>Seq (Store (message_slot k) e) (write_fields rest tail) end.
Definition scalar_args:=List.map strlit ["caller";"target";"current_target";"data";"data_n";"code_address";"code";"code_n"].
Definition scalar_inputs {F} (s:state 64 F):=forall key,List.In key scalar_args -> exists w,has_word s key w.
Definition narrow_arg (e:exp 64):Prop:=match e with
|panLang.Load One _=>True |Var Local key=>List.In key scalar_args|_=>False end.
Lemma narrow_store_frame {F} (s t:state 64 F) m off rhs :
has_word s (strlit "m") m -> scalar_inputs s -> narrow_arg rhs ->
evaluate(Store (message_slot off) rhs,s)=(None,t) ->
forall a,a<>(m+n2w off)%w -> memory t a=memory s a.
Proof.
intros M Scalar Narrow E;destruct rhs;cbn [narrow_arg] in Narrow;try contradiction.
- destruct v;try contradiction;destruct (Scalar _ Narrow) as (val & V);exact (proj2(proj2(local_store_frame s t m _ val off M V E))).
- destruct s0;try contradiction;exact (copy_slot_other _ _ _ _ _ (increment_eval s _ _ _ M) E).
Qed.
Lemma written_fields_return {F} fields tail (s t:state 64 F) m ret :
has_word s (strlit "m") m -> scalar_inputs s -> List.Forall (fun f=>narrow_arg (snd f)) fields ->
evaluate(write_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\
(forall a,protected_field m a (List.map fst fields) -> memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as [|[off rhs] rest IH];intros s M Scalar Types Run.
- exists s;auto.
- inversion Types as [|? ? Head Tail];subst.
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Step & Next).
destruct (store_keeps_bindings _ _ _ _ Step) as (Loc & _).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Loc;exact M).
assert (Sv:scalar_inputs v) by (intros key K;destruct (Scalar key K) as (w & Val);exists w;unfold has_word;rewrite Loc;exact Val).
destruct (IH v Mv Sv Tail Next) as (u & Lu & Frame & End).
exists u;split;[congruence|split;[|exact End]];intros a Out;rewrite Frame.
+ exact (narrow_store_frame _ _ _ _ _ M Scalar Head Step a (Out off (or_introl eq_refl))).
+ intros k In;apply Out;right;exact In.
Qed.
Definition message_middle tail:prog 64:=
Seq (Store (message_slot 40) (local_arg "gas")) (Seq (Store (message_slot 48) (local_arg "reservoir"))
(Seq (Store (message_slot 56) (local_arg "value")) (write_fields payload_fields tail))).
Example checked_message_program : message_program=write_fields first_fields (message_middle depth_program).
Proof. reflexivity. Qed.
Lemma payload_types : List.Forall (fun f=>narrow_arg (snd f)) payload_fields.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma first_types : List.Forall (fun f=>narrow_arg (snd f)) first_fields.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma message_quad_frame {F} (s t:state 64 F) m a b c d :
has_word s (strlit "m") m -> FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(Store (message_slot 56) (local_arg "value"),s)=(None,t) ->
forall x,protected_field m x [56;64;72;80] -> memory t x=memory s x.
Proof.
intros M V E x Out;rewrite (store_coefficient_effect s t (message_slot 56) (local_arg "value") m 56 a b c d (increment_eval s _ _ _ M) V E x).
assert (D0:=Out 56 ltac:(cbn;auto));assert (D1:=Out 64 ltac:(cbn;auto));assert (D2:=Out 72 ltac:(cbn;auto));assert (D3:=Out 80 ltac:(cbn;auto)).
cbn [limb_writes written_value];repeat match goal with |- context [if decide ?P then _ else _]=>destruct (decide P) ;[contradiction|] end;reflexivity.
Qed.

Definition message_arguments {F} (s:state 64 F) gas bank :=
scalar_inputs s /\ has_word s (strlit "gas") gas /\ has_word s (strlit "reservoir") bank /\
(exists a b c d,FLOOKUP (locals s) (strlit "value")=Some(quad a b c d)) /\
exists transfer static disable,has_word s (strlit "transfer") transfer /\
has_word s (strlit "is_static") static /\ has_word s (strlit "disable_pre") disable.
End MessageFields.

Module QFZ.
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
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Lemma new_message_block {F} (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) -> w2n fp<=w2n sp ->
evaluate(function_body guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\ w2n fp<=w2n m /\ w2n m+176<=w2n sp /\
forall a,outside_allocation m 176 a -> memory t a=memory s a.
Proof.
intros C Sp Fp Ordered E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 176) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S & F0 & Above & Room & -> & Mem & _).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;rewrite Sp in S;injection S as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set (m:=scratch_base (n2w 176) sp) in *;specialize (Room Ordered);change (w2n m+176<=w2n sp) in Room.
assert (Al:aligned 3 m=true) by (unfold m,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (M:has_word entry (strlit "m") m) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Body) as (vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite M in Args;injection Args as <-.
destruct (clear_branch_call entry z m _ _ _ _ (eq_trans Cu C) Look Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (_ & Clean).
pose proof (returned_expression _ _ _ _ End) as V;change (FLOOKUP (locals entry) (strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst v;exists m;repeat split;try assumption;try reflexivity.
intros a Out;change (memory z a=memory s a);rewrite Clean by exact Out;change (memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma constructor_arguments {F} (s z:state 64 F) parent m gas bank :
message_arguments s gas bank ->
let next:=set_var (strlit "m") (ValWord m) (set_locals (locals (set_var (strlit "pm") (ValWord parent) s)) z) in
message_arguments next gas bank.
Proof.
intros (Sc & G & B & Q & tr & static & dis & T & S & D) next.
split.
- intros key In;destruct (Sc key In) as (w & Val);exists w.
unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
cbn [scalar_args List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;exact Val.
- destruct Q as (a & b & c & d & V);split;[|split;[|split;[exists a,b,c,d|exists tr,static,dis;repeat split]]];
unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End QFZ.
