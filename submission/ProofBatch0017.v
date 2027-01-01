From Candidate Require Import ProofBatch0015 ProofBatch0016 ProofBatch0000 ProofBatch0001 ProofBatch0007 ProofBatch0004 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0002 ProofBatch0012 ProofBatch0003 ProofBatch0013.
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
From InitE.Compilation Require RawCalls FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack StackAllocation StackRemoval StackNames Sections Frontend Maximum.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word panLang.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel BaselineArtifactLayout Parameters Challenge NatE Observations.
From InitE.Guest Require HostMemory GasLimit Ast.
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
Module Qa4f.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import stack_alloc.
Import stack_allocProof.
Definition Yalv {a} (ds:list(N*prog a)) :=List.forallb(fun np=>negb(fst np=? gc_stub_location) &&alloc_arg(snd np))ds.
Lemma Yalw {a} (ds:list(N*prog a)) :Yalv ds=true ->forall k p,ALOOKUP ds k=Some p ->k<>gc_stub_location/\ alloc_arg p.
Proof.
intros H k p L. apply ALOOKUP_In in L. unfold Yalv in H.
apply List.forallb_forall with(x:=(k,p))in H; [|exact L].
apply andb_prop in H as[N P]. split;[apply N.eqb_neq,negb_true_iff,N|exact P].
Qed.
Example guest_allocation_entries:Yalv RawCalls.rawCalls=true.
Proof. vm_compute. reflexivity. Qed.
End Qa4f.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import stack_alloc.
Import stack_allocProof.
Section AllocationInit.
Context {a:N} {c F:Type}.
Lemma Yalx conf ds oracle(s:stackSem.state a c F) :let raw:=make_init conf(fromAList ds)oracle s in use_store s ->use_stack s -> ~use_alloc s ->code s=fromAList(stack_alloc.compile conf ds) ->compile_oracle s=(I ## (MAP stack_alloc.prog_comp ## I)) ∘ oracle ->tr(stackSem.compile s) (gc_fun s)conf(regs raw)raw=s.
Proof.
intros raw store stack alloc cod orac. apply Bool.not_true_iff_false in alloc.
assert(E:fromAList(stack_alloc.compile conf(toAList(fromAList ds))) =fromAList(stack_alloc.compile conf ds)).
{ apply sptree.spt_eq_thm; [split;apply wf_fromAList|]. intros k.
rewrite !lookup_fromAList. unfold stack_alloc.compile. rewrite !ALOOKUP_APPEND.
destruct(ALOOKUP(stubs conf)k); [reflexivity|].
rewrite !prog_comp_lambda,!ALOOKUP_MAP_2,ALOOKUP_toAList,lookup_fromAList. reflexivity. }
unfold raw,tr,frame,make_init. apply state_ext;cbn;try reflexivity;symmetry;assumption|| (rewrite cod;symmetry;exact E).
Qed.
Lemma Yaly conf ds oracle(s:stackSem.state a c F) : (forall k p,ALOOKUP ds k=Some p ->k<>gc_stub_location/\ alloc_arg p) -> (forall i,FST(SND(oracle i))=[]) ->LST s ->LBD s ->CI(stackSem.compile s)conf(make_init conf(fromAList ds)oracle s).
Proof.
intros entries empty len bitmap. unfold CI. repeat match goal with|- _/\ _=>split end;try reflexivity;try assumption.
- intros k p L. apply entries. rewrite<-lookup_fromAList. exact L.
- intros i k p M. change(is_true(MEM(k,p) (FST(SND(oracle i)))))in M. rewrite empty in M. discriminate.
Qed.
End AllocationInit.
End AllocationInit.
Module Qa4g.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import stack_alloc.
Import stack_allocProof.
Section BitmapInit.
Context {a:N} {c ffi_t:Type}.
Lemma initialized_alloc_bound gen mh bm dsp co jp off sp cd(s si:stackSem.state a c ffi_t) :stack_removeProof.make_init_opt gen mh bm dsp co jp off sp cd s=SOME si ->LENGTH(bitmaps si) +LENGTH(wordSem.buffer_buffer(data_buffer si)) +wordSem.space_left(data_buffer si) <dimword a - 1.
Proof.
unfold stack_removeProof.make_init_opt.
destruct(evaluate _)as[[r|]st]eqn:E; [discriminate|].
destruct(classical_dec _)as[Hprop|Hprop]; [|discriminate].
intros Hsi. injection Hsi as<-.
unfold stack_removeProof.init_prop in Hprop. destruct Hprop as(curr&other&bp&len&Hprop).
cbn[stack_removeProof.init_reduce bitmaps data_buffer wordSem.buffer_buffer wordSem.space_left]in*.
assert(Hlen:LENGTH bm+dsp+1<dimword a)by tauto.
change(LENGTH bm+0+dsp<dimword a - 1). lia.
Qed.
Lemma Yalz jp off gen mh sp start co ds(s:stackSem.state a c ffi_t)bm dsp:stack_removeProof.discharge_these jp off gen mh sp start co ds s ->stack_removeProof.propagate_these s bm dsp ->LBD(stack_removeProof.make_init_any gen mh bm dsp co jp off sp(fromAList ds)s).
Proof.
intros D P. destruct(stack_removeProof.make_init_semantics jp off gen mh sp start co ds s bm dsp(conj D P))as(v&E&_). unfold stack_removeProof.make_init_any. rewrite E. apply(initialized_alloc_bound _ _ _ _ _ _ _ _ _ _ _ E).
Qed.
End BitmapInit.
End Qa4g.
Module Qa4h.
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
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import FrontendWords.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4Z.
Import stackSem.
Import ExactAllocation.
Import AllocationInit.
Local Opaque StackNames.renamed StackAllocation.allocated StackRemoval.removed RawCalls.rawCalls Stack.stackResult WordPipeline.optimized.
Definition YXb:=backend.data_conf baselineBackendConfig.
Definition guest_raw_input {c F} co(s:stackSem.state 64 c F) :=stack_allocProof.make_init YXb(fromAList(snd(snd(snd Stack.stackResult))))co s.
End Qa4h.
Module Qa4i.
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
Theorem Yam0:forall(asm_conf:asm_config a) (code:list(N* (N*wordLang.prog a))) (t:stackSem.state a c ffi_t)k coracle,stackSem.code t=fromAList(SND(SND(SND(word_to_stack.compile asm_conf false code)))) /\ k=reg_count asm_conf - (5+LENGTH(avoid_regs asm_conf)) /\ init_state_ok asm_conf k t coracle/\ ALOOKUP code wordLang.raise_stub_location=NONE/\ ALOOKUP code wordLang.store_consts_stub_location=NONE/\ isPREFIX(FST(word_to_stack.compile asm_conf false code)) (bitmaps t) /\ EVERY(fun '(n, (m,prog)) =>flat_exp_conventions prog&&post_alloc_conventions(reg_count asm_conf - (5+LENGTH(avoid_regs asm_conf)))prog)code ->state_rel asm_conf k 0 0(make_init asm_conf k t(fromAList code)coracle)t[]0.
Proof.
intros asm_conf code t k coracle(Hcode&Ek&Hi&Hr&Hs&Hpre&Hev).
unfold word_to_stack.compile in Hcode,Hpre. cbv zeta in Hcode,Hpre. rewrite<- Ek in Hcode,Hpre,Hev.
destruct(compile_word_to_stack asm_conf false k code(List[n2w 4],1))as[progs[fs[bms i']]]eqn:Ecw.
cbn[FST SND fst snd]in Hcode,Hpre.
assert(HR:state_rel asm_conf k 0 0(make_init asm_conf k t(fromAList code)coracle)t[]0).
{ apply init_state_ok_IMP_state_rel. split; [|split; [|split; [|split]]].
- rewrite Hcode,lookup_fromAList. cbn[ALOOKUP]. rewrite decide_True by reflexivity. reflexivity.
- rewrite Hcode,lookup_fromAList. cbn[ALOOKUP].
rewrite decide_False by(cbv;discriminate). rewrite decide_True by reflexivity. reflexivity.
- intros n wp ac' Hl. rewrite lookup_fromAList in Hl.
pose proof(ALOOKUP_In _ _ _ Hl)as Hin. pose proof(EVERY_In _ _ _ Hev Hin)as Hc. cbn in Hc.
apply andb_prop in Hc as[Hf Hp].
split; [exact Hp|]. split; [exact Hf|].
destruct(compile_word_to_stack_IMP_ALOOKUP asm_conf false code k(List[n2w 4])1 progs fs bms i' n ac' wp(bitmaps t))as(bs&i&bs2&i2&f&sp&Ecp&B1&B2&B3&B4).
{ split; [exact Ecw|]. split; [exact Hl|]. cbn. split; [lia|]. split; [lia|].
replace(1 - 1)with 0 by reflexivity. rewrite DROP_0_eq. exact Hpre. }
exists bs,i,bs2,i2,f,sp. split; [exact Ecp|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
rewrite Hcode,lookup_fromAList. cbn[ALOOKUP].
assert(Hn1:n<>wordLang.raise_stub_location)by(intros ->;congruence).
assert(Hn2:n<>wordLang.store_consts_stub_location)by(intros ->;congruence).
rewrite !decide_False by congruence. exact B4.
- rewrite Hcode, !domain_fromAList. cbn[MAP List.map fst].
rewrite(MAP_FST_compile_word_to_stack _ _ _ _ _ _ _ Ecw).
apply set_ext. intros x. unfold pred_set.INSERT,pred_set.IN. unfold is_true. rewrite !MEM_In. cbn[In].
split;intros H; (destruct H as[H|[H|H]]; [left;congruence|right;left;congruence|right;right;exact H]).
- exact Hi. }
exact HR.
Qed.
End Setup.
End Qa4i.
Module Qa4j.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import Qa3x.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa43 Qa41 Qa40.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa45 Qa4h.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Local Opaque bitmaps.
Definition allocated_start input ms:=stack_removeProof.make_init_any YJR YE4 bitmaps 0 stack_oracle false(asm.addr_offset ac)YAN(fromAList StackAllocation.allocated) (removed_start input ms).
Definition compiled_stack_start input ms:=guest_raw_input stack_oracle(allocated_start input ms).
Definition word_oracle(_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) := ((LENGTH bitmaps,YUg),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->stack_to_labProof.full_make_init(backend.stack_conf baselineBackendConfig)YXb YE4 YAN(asm.addr_offset ac)bitmaps Qa40.YakU(guest_lab_start input ms)Yakb 0 stack_oracle= (compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold Qa40.YakU,YXb. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq.
change(stack_to_lab.jump(backend.stack_conf baselineBackendConfig))with false.
fold YJR.
fold YE4 YAN.
assert(cd:stack_remove.compile false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location StackAllocation.allocated=StackRemoval.removed)by exact StackRemoval.removed_eq.
rewrite cd.
rewrite StackNames.renamed_eq.
change(stack_removeProof.make_init_opt YJR YE4 bitmaps 0 stack_oracle false(asm.addr_offset ac)YAN(fromAList StackAllocation.allocated) (removed_start input ms)=Some v)in opt.
fold YRG.
match goal with|- (stack_allocProof.make_init _ _ _(stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _(stack_namesProof.make_init _ _ ?o2(stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) =_=>change o1 with stack_oracle;change o2 with stack_oracle;change o3 with stack_oracle;assert(E:rs=MAP(stack_names.find_name YRG) [2;3;4])by(vm_compute;reflexivity);try rewrite E end.
fold(named_start input ms). fold(removed_start input ms).
refine(f_equal(fun x=> (compiled_stack_start input ms,x))_). change(stack_removeProof.make_init_opt YJR YE4 bitmaps 0 stack_oracle false(asm.addr_offset ac)YAN(fromAList StackAllocation.allocated) (removed_start input ms)=Some(allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->comp_semantics.init_state_ok ac CompilerConfig.regs(compiled_stack_start input ms)word_oracle.
Proof.
intro R. eapply(stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps(List.tl bitmaps)word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact(concrete_full_init input ms R)].
Qed.
End Qa4j.
Module Qa4k.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa45 Qa4h Qa4i.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4j.
Definition compiled_word_start input ms:=comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList WordPipeline.optimized)word_oracle.
Local Opaque allocated_start stack_removeProof.make_init_any.
Lemma raw_input_bitmaps {c F} co(s:stackSem.state 64 c F) :stackSem.bitmaps(guest_raw_input co s)=stackSem.bitmaps s.
Proof. reflexivity. Qed.
Lemma installed_stack_bitmaps input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :stackSem.bitmaps(compiled_stack_start input ms)=Artifacts.bitmaps.
Proof.
unfold compiled_stack_start;rewrite raw_input_bitmaps.
Local Transparent allocated_start. unfold allocated_start;rewrite stack_removeProof.make_init_any_bitmaps.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
rewrite opt;reflexivity.
Qed.
Lemma optimized_conventions:EVERY(fun '(n,(m,prg)) =>wordConvs.flat_exp_conventions prg&&wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)WordPipeline.optimized.
Proof.
assert(HNS:EVERY(fun '(_,(_,prg)) =>bool_decide(wordConvs.no_share_inst prg \/ISA ac<>Ag32))Frontend.words).
{ apply EVERY_Forall;apply Forall_forall;intros[n[m prg]]H;apply bool_decide_spec;right;discriminate. }
destruct(backendProof.compile_to_word_conventions2 _ _ _ _ _(conj WordPipeline.word_pipeline_eq HNS))as[_[_ H]].
apply EVERY_Forall;apply EVERY_Forall in H;eapply Forall_impl;[|exact H].
intros[n[m prg]]HC;apply bool_decide_spec in HC;apply andb_true_iff;exact(conj(proj1 HC) (proj1(proj2 HC))).
Qed.
Local Opaque allocated_start.
Lemma raw_input_code {c F} co(s:stackSem.state 64 c F) :stackSem.code(guest_raw_input co s)=fromAList(snd(snd(snd Stack.stackResult))).
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :state_rel.state_rel ac CompilerConfig.regs 0 0(compiled_word_start input ms) (compiled_stack_start input ms) []0.
Proof.
unfold compiled_word_start. apply Yam0.
rewrite Stack.stackResult_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact(initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite(installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert(E:fst Stack.stackResult=Artifacts.bitmaps)by(vm_compute;reflexivity).
change(isPREFIX(fst Stack.stackResult)Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End Qa4k.
Module Qa4l.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import Qa3x.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa43.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa45.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4j.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Lemma installed_read_pointers input ms:stack_removeProof.read_pointers(removed_start input ms) = (n2w sourceBase,(n2w stackStart,n2w ramEnd)).
Proof.
assert(reg:forall r,In r[2;3;4] ->FLOOKUP(stackSem.regs(removed_start input ms))r=Some(labSem.read_reg(stack_names.find_name YRG r) (guest_lab_start input ms))).
{ intros r H. apply stack_to_labProof.initial_renamed_regs; [apply riscv_names_bijective|exact H]. }
unfold stack_removeProof.read_pointers;rewrite(reg 2),(reg 3),(reg 4)by(simpl;auto).
destruct bootstrap_endpoint_heap_registers as(_&A&B&C).
change((asmSem.regs bootstrapEndpoint 11,(asmSem.regs bootstrapEndpoint 12,asmSem.regs bootstrapEndpoint 13)) = (n2w sourceBase,(n2w stackStart,n2w ramEnd))).
rewrite A,B,C;reflexivity.
Qed.
Lemma opt_init_limits {a c F} gen mh bm dsp co jump off k cd(s t:stackSem.state a c F) :stack_removeProof.make_init_opt gen mh bm dsp co jump off k cd s=Some t ->stack_removeProof.stack_heap_limit_ok t(stack_removeProof.get_stack_heap_limit mh(stack_removeProof.read_pointers s)).
Proof.
unfold stack_removeProof.make_init_opt.
destruct(evaluate _)as[[r|]u];[discriminate|].
destruct(classical_dec _)as[H|H];[|discriminate].
intro E;injection E as<-.
destruct H as(curr&other&bp&len&H).
do 17 destruct H as[_ H];exact(proj1 H).
Qed.
Lemma installed_limits input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :stack_removeProof.stack_heap_limit_ok(allocated_start input ms) (2097104,1944059904).
Proof.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
pose proof(opt_init_limits _ _ _ _ _ _ _ _ _ _ _ opt)as H.
rewrite installed_read_pointers in H.
assert(E:stack_removeProof.get_stack_heap_limit YE4((n2w sourceBase:word 64),(n2w stackStart,n2w ramEnd))=(2097104,1944059904))by(vm_compute;reflexivity).
rewrite E in H.
unfold allocated_start,stack_removeProof.make_init_any;rewrite opt;exact H.
Qed.
End Qa4l.
Module Qa4m.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import Qa3x.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa45.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4j.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4l.
Import PackedWordMemory BootstrapInstalledMemory.
Definition Yam1:=stack_removeProof.addresses(n2w sourceBase:word 64)3888119808.
Lemma Yam2 {a c F} gen mh bm dsp co j off k cd(s u v:stackSem.state a c F) :stackSem.evaluate(stack_remove.init_code gen mh k,s)=(None,u) ->stack_removeProof.make_init_opt gen mh bm dsp co j off k cd s=Some v ->v=stack_removeProof.init_reduce gen j off k cd bm dsp co u.
Proof. intros E;unfold stack_removeProof.make_init_opt;rewrite E;destruct(classical_dec _);congruence. Qed.
Lemma installed_heap input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :let s:=allocated_start input ms in FLOOKUP(stackSem.store s)stackLang.CurrHeap=Some(Word(n2w sourceBase)) /\ stackSem.mdomain s=Yam1/\ stackSem.sh_mdomain s=stackSem.sh_mdomain(removed_start input ms) /\ (forall a,a IN Yam1 ->stackSem.memory s a=stackSem.memory(removed_start input ms)a).
Proof.
intros s. set(s2:=removed_start input ms).
pose proof(named_discharge input ms)as HD.
pose proof(removed_memory_setup input ms R)as HP.
pose proof(pan_to_targetProof.init_code_pre_from_initialization _ _ _ _ _ _ _ _ _ _ _ HD HP)as Pre.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj HD HP))as(v&opt&_).
destruct HD as(HEv&HOrc&HCo&HCd&Hsp8&HOne&HSaved&HNoStack&HNoStore&HNoAlloc&HMaxHeap).
assert(CR:stack_removeProof.code_rel false(addr_offset ac)YAN(fromAList StackAllocation.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert(Err:lookup stack_remove.stack_err_lab(stackSem.code s2)=Some(stack_remove.halt_inst(n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof(stack_removeProof.init_code_thm YJR YE4 YAN bitmaps 0 s2 false(addr_offset ac) (fromAList StackAllocation.allocated)stack_oracle(conj Pre(conj CR(conj HCo(conj HOrc(conj Err HMaxHeap))))))as Facts.
fold s2 in Facts,opt.
destruct(stackSem.evaluate(stack_remove.init_code YJR YE4 YAN,s2))as[[res|]t]eqn:E;[contradiction|].
destruct Facts as((w2&w3&w4&R2&A2&O2&R4&A4&L24&O4&O3&R3) &Rel&F&Init&Md&Sh&Mem).
assert(ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn[THE wordSem.theWord]in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert(bound:=O3 ltac:(repeat split;vm_compute;reflexivity||discriminate)).
set(red:=stack_removeProof.init_reduce YJR false(addr_offset ac)YAN(fromAList StackAllocation.allocated)bitmaps 0 stack_oracle t).
assert(eqs:s=red).
{ unfold s,allocated_start,stack_removeProof.make_init_any. fold s2. rewrite opt.
exact(Yam2 _ _ _ _ _ _ _ _ _ _ _ _ E opt). }
fold red in Rel,Mem. rewrite eqs.
assert(dom:stackSem.mdomain red=Yam1).
{ unfold red,stack_removeProof.init_reduce;cbv zeta;cbn[stackSem.mdomain].
rewrite(stack_removeProof.FAPPLY_SOME _ _ _ O2),(stack_removeProof.FAPPLY_SOME _ _ _ bound).
cbn[wordSem.theWord]. unfold Yam1;f_equal;vm_compute;reflexivity. }
split.
- unfold stack_removeProof.state_rel in Rel. destruct Rel as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Curr&_).
rewrite<-Curr;exact O2.
- split;[exact dom|]. split;[symmetry;exact Sh|].
intros a H. symmetry;apply(proj1(fun2set_eq _ _ _)Mem);rewrite dom;exact H.
Qed.
End Qa4m.
Module Qa4n.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import Qa3x.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa43 Qa40.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa4h.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4j.
Import Qa4k.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4l.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4m Qa4I Qa4J Qa4M.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Definition Y7V(addr:word 64) :=panSem.Word(packedMemoryWord installedMemory addr).
Lemma Yam3 addr:ordinaryDomain addr ->sourceMemory addr=Y7V addr.
Proof.
intro H. pose proof(installed_ordinary_word addr H)as E.
change(Word(packedMemoryWord installedMemory addr)=crep_to_loopProof.wlab_wloc(sourceMemory addr))in E.
symmetry;exact(f_equal pan_to_wordProof.wloc_wlab E).
Qed.
Definition unoptimized_word_start input ms:=wordSem.set_code(fromAList FrontendWords.words) (compiled_word_start input ms).
Lemma Yam4 input:Yam1=crepSem.memaddrs(YF9 input Y7V).
Proof.
change(pan_globalsProof.addresses(n2w sourceBase) (3888119741+67) =ordinaryDomain UNION pan_globalsProof.addresses(n2w heapEnd)globalsWords).
pose proof(pan_globalsProof.addresses_split(n2w sourceBase:word 64)3888119741 67)as E.
assert(T:(n2w sourceBase+bytes_in_word*n2w 3888119741:word 64)%w=n2w heapEnd)by(vm_compute;reflexivity).
rewrite T in E;exact E.
Qed.
Lemma initial_fields {c F} co(s:stackSem.state 64 c F) :let t:=guest_raw_input co s in stackSem.mdomain t=stackSem.mdomain s/\ stackSem.sh_mdomain t=stackSem.sh_mdomain s/\ stackSem.memory t=stackSem.memory s/\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :crep_to_loopProof.mem_rel Y7V(wordSem.memory(unoptimized_word_start input ms)) (crepSem.memaddrs(YF9 input Y7V)).
Proof.
destruct(installed_heap input ms R)as(_&_&_&M).
intros a H;rewrite<- Yam4 in H.
change(packedWordMemory installedMemory a=stackSem.memory(guest_raw_input stack_oracle(allocated_start input ms))a).
rewrite(proj1(proj2(proj2(initial_fields stack_oracle(allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel(YalM input Y7V(wordSem.clock w) (wordSem.memory w))w.
Proof.
intros w;apply(guest_word_state_rel _ _ _(n2w 1944059904*bytes_in_word)%w).
all:pose proof(initial_fields stack_oracle(allocated_start input ms))as(Md&Sd&Sm&St).
- change(stackSem.mdomain(guest_raw_input stack_oracle(allocated_start input ms))=crepSem.memaddrs(YF9 input Y7V)).
rewrite Md,(proj1(proj2(installed_heap input ms R)));apply Yam4.
- change(stackSem.sh_mdomain(guest_raw_input stack_oracle(allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1(proj2(proj2(installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change(stackSem.be(compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof(pan_to_targetProof.full_make_init_be(backend.stack_conf baselineBackendConfig)YXb YE4 YAN(addr_offset ac)bitmaps Qa40.YakU(guest_lab_start input ms)Yakb 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(stackSem.ffi(compiled_stack_start input ms)=sourceFfi input).
pose proof(stack_to_labProof.full_make_init_ffi(backend.stack_conf baselineBackendConfig)YXb YE4 YAN(addr_offset ac)bitmaps Qa40.YakU(guest_lab_start input ms)Yakb 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(FLOOKUP(stackSem.store(guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_heap input ms R)).
- change(FLOOKUP(stackSem.store(guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_limits input ms R)).
- change((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End Qa4n.
Module Qa4o.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa4h.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4j.
Import Qa4k.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4l.
Lemma Yam5:code.no_install_code(fromAList WordPipeline.optimized) /\ code.no_alloc_code(fromAList WordPipeline.optimized).
Proof.
pose proof(pan_to_wordProof.first_compile_prog_all_distinct(ISA ac)sourceDeclarations source_distinct_names)as D.
pose proof(pan_to_wordProof.pan_to_word_compile_prog_no_alloc_code _ _ _ Frontend.frontend_eq)as A.
pose proof(pan_to_wordProof.pan_to_word_compile_prog_no_install_code _ _ _ Frontend.frontend_eq)as I.
pose proof(pan_to_wordProof.pan_to_word_compile_prog_no_mt_code _ _ _ Frontend.frontend_eq)as M.
change(is_true(ALL_DISTINCT(MAP FST(pan_to_word.compile_prog(ISA ac)sourceDeclarations))))in D.
unfold ac in D;rewrite Frontend.frontend_eq in D.
destruct(word_to_word_compile_no_install_no_alloc _ _ _ _ _(conj WordPipeline.word_pipeline_eq(conj D(conj M I))))as[NI NA].
exact(conj NI(NA A)).
Qed.
Lemma Yam6 {a c F} p(s:wordSem.state a c F)k j r q t u:wordSem.evaluate(p,wordSem.set_clock k s)=(r,t) ->r<>Some wordSem.TimeOut ->wordSem.evaluate(p,wordSem.set_clock j s)=(q,u) ->q<>Some wordSem.TimeOut ->r=q.
Proof.
intros E N E' N'. pose proof(clock.evaluate_add_clock j _ _ _ _(conj E N))as H.
pose proof(clock.evaluate_add_clock k _ _ _ _(conj E' N'))as H'.
change(wordSem.evaluate(p,wordSem.set_clock(k+j)s)=(r,wordSem.set_clock(wordSem.clock t+j)t))in H.
change(wordSem.evaluate(p,wordSem.set_clock(j+k)s)=(q,wordSem.set_clock(wordSem.clock u+k)u))in H'.
rewrite N.add_comm in H';congruence.
Qed.
Lemma raw_stack_length {c F} co(s:stackSem.state 64 c F) :LENGTH(stackSem.stack(guest_raw_input co s))=LENGTH(stackSem.stack s).
Proof. reflexivity. Qed.
Lemma Yam7 {c F} (s:wordSem.state 64 c F)start ck r t:wordSem.evaluate(wordLang.Call None(Some start) [0]None,wordSem.set_clock ck s)=(r,t) ->code.no_install_code(wordSem.code s) ->code.no_alloc_code(wordSem.code s) ->wordSem.stack_limit t=wordSem.stack_limit s.
Proof.
intros HE NI NA.
refine(proj2(evaluate_stack_size_limit_const_panLang _(wordSem.set_clock ck s)r t(conj HE(conj _(conj NI(conj _ NA)))))).
all:unfold wordConvs.no_install,wordConvs.no_alloc;cbn[wordConvs.not_created_subprogs];repeat split;try exact Logic.I;intros H;discriminate.
Qed.
Lemma Yam8(m:option N) :is_true(backendProps.option_le m(Some 539)) ->exists n,m=Some n/\ n<=539.
Proof. destruct m as[n|];[intro H;exists n;split;[reflexivity|apply N.leb_le,H]|discriminate]. Qed.
Lemma installed_safe_for_space input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms)k r u:let w:=compiled_word_start input ms in let call:=wordLang.Call None(Some bvl_to_bvi.InitGlobals_location) [0]None in wordSem.evaluate(call,wordSem.set_clock k w)=(r,u) ->r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->wordSem.word_lang_safe_for_space w bvl_to_bvi.InitGlobals_location.
Proof.
intros w call E NE NT ck res t HE.
assert(good:res<>Some wordSem.Error).
{ intros ->;apply NE;eapply Yam6;[exact E|exact NT|exact HE|discriminate]. }
pose proof(word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location[0] (wordSem.set_clock ck w)res t(fromAList WordPipeline.optimized) (conj HE(conj good(sptree.subspt_refl(fromAList WordPipeline.optimized)))))as HM.
destruct Yam5 as[NI NA].
pose proof(Yam7 w _ ck _ _ HE NI NA)as C.
change(is_true(backendProps.option_le(wordSem.stack_max t) (OPTION_MAP2 MAX(Some 1) (OPTION_MAP2 N.add(Some 1) (word_depth.max_depth(wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location(fromAList WordPipeline.optimized)))))))in HM.
assert(frames:wordSem.state_stack_size w=word_to_stack.stack_frame_size(fst(snd Stack.stackResult))).
{ unfold w,compiled_word_start;eapply pan_to_targetProof.initial_stack_frames;[exact Stack.stackResult_eq|reflexivity]. }
rewrite frames,Maximum.maximum_eq in HM.
change(is_true(backendProps.option_le(wordSem.stack_max t) (Some 539)))in HM.
destruct(Yam8 _ HM)as(m&Em&Bm).
exists m;split;[exact Em|]. rewrite C.
change(m<=LENGTH(stackSem.stack(guest_raw_input stack_oracle(allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2(proj2(installed_limits input ms R))).
change(m<=2097104). clear -Bm;lia.
Qed.
End Qa4o.
Module Qa4p.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import Qa4M.
Lemma Yam9 {a c F} (tab:spt(prog a))reg:lookup 1 tab=Some(Seq(Inst(Const reg(n2w 0))) (stackLang.Halt reg)) ->halt_assum F c tab.
Proof.
intros entry s[sub Hclk]. pose proof(proj1(subspt_lookup _ _)sub _ _ entry)as Hl.
rewrite evaluate_eqn. cbn[evaluate_body find_code]. rewrite Hl.
assert(Ec: (clock s=? 0) =false)by(apply N.eqb_neq;exact Hclk).
match goal with|- context[bool_decide ?P] =>replace(bool_decide P)with true by(symmetry;apply bool_decide_spec;reflexivity)end.
rewrite Ec;cbn[negb]. rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body]. rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body inst stackSem.assign stackSem.word_exp].
rewrite evaluate_eqn;cbn[evaluate_body].
unfold stackSem.get_var,stackSem.set_var. cbn[stackSem.set_regs stackSem.regs].
rewrite FLOOKUP_UPDATE. destruct(decide(reg=reg)); [|contradiction].
cbn[bad_fun_return]. eexists. split; [reflexivity|]. split;reflexivity.
Qed.
Lemma renamed_halts {c F} :halt_assum F c(fromAList StackNames.renamed).
Proof. eapply Yam9. rewrite lookup_fromAList. vm_compute. reflexivity. Qed.
Lemma word_flatten_finish {c F} (s:stackSem.state 64 c F)wr out:code s=fromAList StackNames.renamed ->YYh wr out ->let r:=OPTION_MAP gc.compile_result wr in halt_view r=Some(targetSem.Halt out) \/exists n,r=Some(Result(Loc n 0)) /\ out=Success/\ (forall u:stackSem.state 64 c F,subspt(code s) (code u) /\ clock u<>0 ->exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\ ffi v=ffi u/\ clock v=clock u-1).
Proof.
intros code_ok result. destruct wr as[[|ret v| | | | | |]|];cbn[YYh]in result;try contradiction.
all:lazymatch type of result with _/\ _=>destruct result as[-> ->];right;exists 1;split; [reflexivity|];split;[reflexivity|rewrite code_ok;exact renamed_halts] |_=>subst out;left;reflexivity end.
Qed.
End Qa4p.
Module Qa4q.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Section GuestEntry.
Context {c ffi_t:Type}.
End GuestEntry.
End Qa4q.
Module Qa4r.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
End Qa4r.
Module Qa4s.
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
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import FrontendWords.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4Z.
Import stackSem.
Import ExactAllocation.
Import AllocationInit.
End Qa4s.
Module Qa4t.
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import QmN.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
End Qa4t.
Module Qa4u.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3f QG Qah Q2Q QmN.
Open Scope N_scope.
Example entry_rate:valid entry_call=true.
Proof. vm_compute;reflexivity. Qed.
Definition YamA work:=YaNq(work/2-Ya4q).
End Qa4u.
Module Qog.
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
Import QT QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QJ.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import QcV Qa3e QtQ Qa4u QmN.
Definition YamB n:=1+Yajg YajZ(n+119).
Lemma YamC {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->sh_memaddrs t=sh_memaddrs s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Local Opaque guestAst panSem.evaluate evaluate_decls.
Definition YamD n:=YamA(YamB n).
End Qog.
Module Qa4v.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QcQ QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QhC.
Import QJP Qbn Qao.
Theorem YamE {F} name key rhs body b:nested_stride name body=Some 0 ->nested_stride key body=Some 1 -> (forall(s t:state 64 F),mapped s ->evaluate(body,s)=(None,t) ->exists v,eval s(LoadByte(indexed_address name key 1))=Some v) -> @Yb1 F YA body b ->let p:=While(Cmp Lower(Var Local key)rhs)body in @Yb1 F YA p(YA p+(YA p+b)*Yko 1).
Proof.
intros frame step inside price p s r t k M E nt W.
set(rank:=fun st:state 64 F=>1+match eval st(indexed_address name key 1)with Some(Val(Word w))=>Yye w 1|_=>0 end).
unfold p in*;clear p.
set(g:=Cmp Lower(Var Local key)rhs:exp 64)in*.
assert(cost:k<=YA(While g body)+(YA(While g body)+b)*rank s).
{ eapply(Yos YA g body(fun st j=>mapped st/\ j=rank st)b);[|split;[exact M|reflexivity]|exact E|exact nt|exact W].
intros st j v res u[Map ->]G nz clk B good.
destruct(lower_true _ _ _ _ G nz)as(i&up&I&U&L).
pose proof(YhI _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta.
split;[intros h H;exact(price(dec_clock st)_ _ h Map B good H)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia|contradiction].
destruct(inside(dec_clock st)u Map B)as(val&Read).
destruct(Ya7I true _(dec_clock st)_(proj2 Map)Read)as(w&A&valid).
destruct(Ya7G _ _ _ _ _ A)as(p&idx&P&Idx&Eq);injection Eq as ->.
change(Ya st key idx)in Idx;unfold Ya in Idx,I;rewrite I in Idx;injection Idx as<-.
pose proof(YhI _ _ _ frame(dec_clock st)p P)as same;rewrite B,(proj1 WORD_ADD_0)in same.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank;rewrite(Yvy u name key p _ 1 same delta),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya26;[split;reflexivity||discriminate|exact valid].
}
unfold rank in cost;eapply N.le_trans;[exact cost|].
apply N.add_le_mono_l,N.mul_le_mono_l;unfold Yko.
destruct(eval s _)as[[[w]| | ]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End Qa4v.
Module Qa4w.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa4v QhC Qa0c Qa8 Qbn QT Qao Qfj.
Open Scope N_scope.
Lemma YamF {F} (s t:state 64 F):evaluate(snd length_loop,s)=(None,t) ->exists v,eval s(LoadByte(indexed_address(strlit "p") (strlit "i")1))=Some v.
Proof.
set(ld:=LoadByte(indexed_address(strlit "p") (strlit "i")1)).
set(sh:=panLang.Shift ast.Lsl(Var Local(strlit "v")) (Const(n2w 8)):exp 64).
destruct(eval s ld)eqn:L;[eauto|].
intro Run;change(evaluate(Seq(Assign Local(strlit "v") (Op Or[sh;ld])) (Assign Local(strlit "i") (Op Add[Var Local(strlit "i");Const(n2w 1)])),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
assert(B:eval s(Op Or[sh;ld])=None)by(cbn[eval extra.OPT_MMAP];destruct(eval s sh);now rewrite ?L).
rewrite B in Run;discriminate.
Qed.
Definition YamG callee g b:=option_map(fun price=>(YA(While g b)+price)*Yko 1) (Yda callee b).
Lemma YamH {F} callee n: @Ydq F callee ->normal_quote_using(YamG callee)callee(Yh guestFn_rlp_read_length)=Some n -> @Yb1 F YA(Yh guestFn_rlp_read_length)n.
Proof.
intro Env;apply YCj;[exact Env|].
cbn[Yh guestFn_rlp_read_length body loop_obligations];repeat split.
intros extra Q;unfold YamG in Q.
change(option_map(fun price=>(YA(While(fst length_loop) (snd length_loop))+price)*Yko 1) (Yda callee(snd length_loop))=Some extra)in Q.
destruct(Yda callee(snd length_loop))as[b|]eqn:Quote;[|discriminate];injection Q as<-.
apply(@YamE F(strlit "p") (strlit "i") (Var Local(strlit "n")) (snd length_loop)b);[reflexivity|reflexivity|intros;eapply YamF;eassumption|].
exact(YdY _ Env _ _ Quote).
Qed.
End Qa4w.
Module Q3V.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa4w Qdb Qk7 Qbx Qa8 QxO Qa3U QbA Qpk QN QT Qbn Qao.
Open Scope N_scope.
Definition YamI(m:YoP):=match normal_quote_using(YamG(YaI m)) (YaI m) (Yh guestFn_rlp_read_length)with|Some price=>m|+ (strlit "rlp_read_length",price) |None=>m end.
Lemma YamJ {F} m:@Ydq F(YaI m) -> @Ydq F(YaI(YamI m)).
Proof.
intro Env;unfold YamI;destruct(normal_quote_using _ _ _)as[n|]eqn:Q;[|exact Env].
exact(YlX m _ _ _ _ n Env Ya8l(YamH _ _ Env Q)).
Qed.
Local Opaque Yi traversal_quote YaI.
Definition YamK(m:YoP)f:YoP:=match FLOOKUP Yi f with Some(args,(p,_))=>match traversal_quote f args(YaI m)p with|Some n=>m|+ (f,n)|None=>m end|None=>m end.
Lemma YamL {F} m f: @Ydq F(YaI m) -> @Ydq F(YaI(YamK m f)).
Proof.
intro Env;unfold YamK;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(traversal_quote f ps _ p)as[n|]eqn:Q;[|exact Env].
exact(YlX m f ps p sh n Env D(YaKD _ _ _ _ _ _ Env D Q)).
Qed.
Definition YamM:=map strlit["rlp_item_header";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";
"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";
"tx_scalar_word";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item"].
Definition YamN:=fold_left YaiJ YaiK(fold_left YamK YamM(YamI decoder_table)).
Local Opaque YamI YamK YaiJ decoder_table.
Lemma YamO {F}:@Ydq F(YaI YamN).
Proof.
apply(YaiN YaiJ(fun m=>@Ydq F(YaI m))YaiK(@YaiM F)); [intros;assumption|].
apply(YaiN YamK(fun m=>@Ydq F(YaI m))YamM); [intros;apply YamL;assumption|intros;assumption|apply YamJ,YaiI].
Qed.
Definition YamP:=5760375972377554782940392174565145127918624695372098818900296729599450.
Example mapped_decoder_checked:YaI YamN(strlit "decode_transaction")=Some YamP.
Proof. vm_compute;reflexivity. Qed.
Theorem YamQ {F}:@Yb1 F YA(Yh guestFn_decode_transaction)YamP.
Proof.
eapply(@YamO F(strlit "decode_transaction") [(strlit "p",One);(strlit "len",One)]_ One); [vm_compute;reflexivity|exact mapped_decoder_checked].
Qed.
End Q3V.
Module Qa4x.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QhC.
Import QJP Qbn Qao.
Lemma YamR {F} guard body base key scale stride byte b:Ya9d body=Some(byte,indexed_address base key scale) ->nested_stride base body=Some 0 ->nested_stride key body=Some stride ->0<stride*scale<=32 -> @Yb1 F YA body b ->let cost:=YA(While guard body)in @Yb1 F YA(While guard body) (cost+(cost+b)*Yko(stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y5u base key scale stride st).
assert(bound:h<=cost+(cost+b)*rank s).
{ eapply(Yos YA guard body(fun st k=>mapped st/\ k=rank st)b); [|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(price(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:destruct(Ya9e _ _ _ _ _ _ read B ltac:(auto))as[val V];destruct(Ya7I _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhI _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhI _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhI _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|reflexivity]].
unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ scale p' i'),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya26;assumption.
}
unfold rank,Y5u in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yko;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Import string.
Import mlstring.
Import Ast.
Import QT Qbx Qe4 Q3V Qa8.
Definition YAb:=Yh guestFn_is_valid_versioned_hashes.
Definition YamS:=match YAb with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)_)))))))=>(g,b) |_=>(Const(n2w 0),panLang.Skip)end.
Definition YamT:=YaK0 YamN(strlit "tx_is_blob").
Definition YamU:=Ym4(YaI YamT)1(snd YamS).
Definition YamV:=5760375972377554782940392174565145128012725467914448658134553160905133.
Example versioned_row_checked:YamU=Some YamV.
Proof. vm_compute;reflexivity. Qed.
Lemma YamW {F}:@Ydq F(YaI YamT).
Proof. exact(YaK2 _ _(@YamO F)). Qed.
Local Opaque YamT YaI.
Lemma YamX {F}:@Yb1 F YA(snd YamS)YamV.
Proof.
exact(YaIV _ 1 YamW _ _ versioned_row_checked).
Qed.
Definition YamY(g:exp 64)(b:prog 64):=Some((YA(While g b)+YamV)*Yko 16).
Definition YamZ:=normal_quote_using YamY(fun _=>None)YAb.
Lemma Yama {F} n:YamZ=Some n ->@Yb1 F YA YAb n.
Proof.
intro Q;refine(@YCj F YamY(fun _=>None)_ YAb n _ Q);[intros f args p sh k D H;discriminate H|].
unfold YAb,Yh;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra[= <-];exact(@YamR F(fst YamS) (snd YamS) (strlit "txs") (strlit "i")16 1 false YamV eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate) (@YamX F)).
Qed.
Definition Yamb:=11198515775532184686996086594514917693225842687524903165283631176766436040362507.
Example versioned_scan_checked:YamZ=Some Yamb.
Proof. vm_compute;reflexivity. Qed.
End Qa4x.
Module QrR.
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
Import QT Qa8 Qao QN QbA Qkn QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
  Definition open_cost:Type:=(N*list mlstring)%type.
Definition Y4y(n:N):open_cost:=(n,[]).
Definition Yamc(x y:open_cost):open_cost:=(fst x+fst y,snd x++snd y).
Definition Yamd(x y:open_cost):option open_cost:=match snd x,snd y with|[],[]=>Some(Y4y(N.max(fst x)(fst y)))|_,_=>None end.
Definition Yame op(x y:option open_cost):option open_cost:=match x,y with Some a,Some b=>op a b|_,_=>None end.
Definition Yamf:=Yame(fun a b=>Some(Yamc a b)).
Definition Yamg n:=option_map(fun x:open_cost=>(n+fst x,snd x)).
Fixpoint fine_open_quote(env:mlstring->option open_cost) (p:prog 64):option open_cost:=Yamg(YA p) (match p with|Dec _ _ _ q=>fine_open_quote env q|Seq a b=>Yamf(fine_open_quote env a)(fine_open_quote env b) |If _ a b=>Yame Yamd(fine_open_quote env a)(fine_open_quote env b) |DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>Yamf(env f)(fine_open_quote env q) |panLang.Call _ f _=>env f|While g b=>option_map Y4y(YaE9 YA g b) |_=>Some(Y4y 0)end).
Definition open_value(prices:mlstring->N) (x:open_cost):=fst x+fold_right N.add 0(map prices(snd x)).
Definition YWb prices(x:option open_cost)(y:option N):=forall t,x=Some t ->y=Some(open_value prices t).
Lemma Yamh prices v:YWb prices(option_map Y4y v)v.
Proof. destruct v as[n|];intros x;[intros[= <-];unfold open_value,Y4y;cbn;rewrite N.add_0_r;reflexivity|discriminate]. Qed.
Lemma Yami prices n a b:YWb prices a b ->YWb prices(Yamg n a)(Yix n b).
Proof.
intros A;destruct a as[x|];intros t;[|discriminate];intros[= <-];rewrite(A _ eq_refl);unfold Yix,open_value;cbn[option_map fst snd];f_equal;lia.
Qed.
Lemma Yamj prices x y:open_value prices(Yamc x y)=open_value prices x+open_value prices y.
Proof.
destruct x as[a xs],y as[b ys];unfold open_value,Yamc;cbn[fst snd];rewrite map_app,fold_right_app.
assert(Sum:forall l z,fold_right N.add z l=fold_right N.add 0 l+z)by(induction l;intros z;cbn;[lia|rewrite IHl;lia]).
rewrite Sum;lia.
Qed.
Lemma Yamk prices a b c d:YWb prices a c ->YWb prices b d ->YWb prices(Yamf a b)(Yn4 c d).
Proof.
intros A B;destruct a as[x|],b as[y|];intros t Q;try discriminate Q;injection Q as<-.
rewrite(A _ eq_refl),(B _ eq_refl),Yamj;reflexivity.
Qed.
Lemma Yaml prices a b c d:YWb prices a c ->YWb prices b d ->YWb prices(Yame Yamd a b)(YyZ N.max c d).
Proof.
intros A B;destruct a as[[x xs]|],b as[[y ys]|];intros t Q;try discriminate Q.
destruct xs,ys;try discriminate Q;injection Q as<-;rewrite(A _ eq_refl),(B _ eq_refl).
unfold open_value,Y4y;cbn[fst snd map fold_right YyZ];rewrite !N.add_0_r;reflexivity.
Qed.
Theorem Yamm prices env callee:(forall f,YWb prices(env f)(callee f)) ->forall p,YWb prices(fine_open_quote env p)(Yda callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply Yami;try solve[exact(Yamh prices(Some 0))|apply Yamh|apply IH|apply Yamk;apply IH|apply Yaml;apply IH|apply Yamk;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Yamk;[apply Calls|apply IH].
Qed.
End QrR.
Module Qk5.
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
Import QT Qa8 QN Qbx QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QxO QdA Qk7 Ql6.
Import list.
Import QcV QoA QeL QdA QJ.
Definition Yamn:=Ya6t|+ (strlit "validate_headers",Ya9S) .
Lemma Yamo {F}:@YPg F Yamn.
Proof.
unfold Yamn;apply Ya4y;[exact Ya6u|exact Ya9U].
Qed.
Definition Yamp table f:=match FLOOKUP Yi f,FLOOKUP table f with|Some(args,(p,sh)),Some ticks=>if ALL_DISTINCT(List.map fst args)then Some(YnH p ticks)else None|_,_=>None end.
Lemma Yamq {F} table:@YPg F table ->@Ydq F(Yamp table).
Proof.
intros Env f args p sh n Decl;unfold Yamp;rewrite Decl;destruct(FLOOKUP table f)as[ticks|]eqn:T;[|discriminate].
destruct(ALL_DISTINCT _)eqn:Ok;[|discriminate];intros[= <-];exact(YajY f args p sh ticks Decl Ok(Env _ _ T)).
Qed.
Definition Yamr:=List.map strlit["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_len";"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";"u256_div";"taylor_exponential";"calculate_blob_gas_price";"u256_gt";"udiv";"calculate_excess_blob_gas";"check_gas_limit";"u256_sub";"calculate_base_fee_per_gas";"u256_eq";"memeq";"heap_mark";"alloc";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"heap_release";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"bit_length64";"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";"encode_header";"header_hash";"validate_header"].
Definition Yams:=fold_left YvT Yamr Yaih.
Definition Yamt {F}:@Ydq F(YaI Yams):=YaiN YvT(fun m=>@Ydq F(YaI m))Yamr(fun a b H _=>YLU a b H)Yamr Yaih(fun b H=>H)Yaii.
Definition Yamu f:=match YaI Yams f with|Some fine=>match Yamp Yamn f with Some fallback=>Some(N.min fine fallback)|None=>Some fine end|None=>Yamp Yamn f end.
Lemma Yamv {F}:@Ydq F Yamu.
Proof.
intros f args p sh n D;unfold Yamu;pose proof(@Yamq F _ Yamo)as Env.
destruct(YaI Yams f)as[a|]eqn:A;[|exact(Env _ _ _ _ _ D)].
destruct(Yamp _ f)as[b|]eqn:B;[|intros[= <-];exact(Yamt _ _ _ _ _ D A)].
intros[= <-]s r t k M E Good W;apply N.min_glb;[exact(Yamt _ _ _ _ _ D A s r t k M E Good W)|exact(Env _ _ _ _ _ D B s r t k M E Good W)].
Qed.
Import Qa4x.
Definition Yamw(si ph eb:N)f:=if bool_decide(f=strlit "execute_block")then eb else if bool_decide(f=strlit "payload_header")then ph else si.
Definition Yamx:=358531296895923429249071799423985120077309291951829286287985426715806731383808634138.
Example attempt_decls:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)) /\ FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)) /\ FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)) /\ FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(YAb,One)).
Proof. vm_compute;repeat split. Qed.
Local Opaque Yi Yamu Yamx.
End Qk5.
Module Qa4y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ Qar QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 Qew Qa0x.
Definition Yamy {F} (need:bool)p n:=forall(s:state 64 F)r t,mapped s -> (need=true ->YZ s) ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->clock s<=n+clock t.
Definition Yamz {F} f n:=forall(args:list(panSem.v 64))p ls sh,lookup_code Yi f args=Some(p,(ls,sh)) -> @Yamy F true p n.
Lemma Yan0 {F} need p n: @YuA F p n -> @Yamy F need p n.
Proof. intros P s r t M _;apply P,M. Qed.
Lemma Yan1 {F} f n: @Y81 F f n -> @Yamz F f n.
Proof. intros P args p ls sh L;apply Yan0,(P _ _ _ _ L). Qed.
Lemma Yan2 {F} f args p shape n:FLOOKUP Yi f=Some(args,(p,shape)) -> @Yamy F true p n -> @Yamz F f n.
Proof. intros D B vs body ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-;exact B|discriminate L]. Qed.
Lemma scoped_decl {F} need key sh e p n: @Yamy F need p n -> @Yamy F need(Dec key sh e p)n.
Proof. intros P s r t M A E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e); [|injection E as<- <-;lia]. destruct(bool_decide _); [|injection E as<- <-;lia].
destruct(evaluate(p,_))as[o u]eqn:L. injection E as<- <-. match type of L with evaluate(_,?entry) =_=>exact(P entry _ _ M A L good)end.
Qed.
Lemma scoped_seq {F} need p q m n: @Yamy F true p m -> @Yamy F need q n -> (need=true ->forall(s t:state 64 F),mapped s ->YZ s ->evaluate(p,s)=(None,t) ->YZ t) -> @Yamy F true(Seq p q) (m+n).
Proof.
intros P Q Keep s r t M A E good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[exit|]u]eqn:L.
- injection E as<- <-;specialize(P _ _ _ M A L good);lia.
- specialize(P _ _ _ M A L ltac:(discriminate));specialize(Q _ _ _(YI _ _ _ _ L M) (fun H=>Keep H s u M(A eq_refl)L)E good);lia.
Qed.
Lemma Yan3 {F} need key shape f args tail m n: @Yamz F f m -> @Yamy F need tail n -> (need=true -> @frame_call F f) -> @Yamy F true(DecCall key shape f args tail) (1+m+n).
Proof.
intros P Q Keep s r t M Arena E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]; [|injection E as<- <-;lia].
rewrite(proj1 M)in E. destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L; [|injection E as<- <-;lia].
destruct(clock s=? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o u]eqn:A.
assert(YYt:o<>Some panSem.TimeOut)by(intros ->;injection E as<- _;contradiction).
specialize(P _ _ _ _ L(set_locals ls(dec_clock s))_ _ M Arena A YYt). cbn[clock set_locals dec_clock set_clock]in P.
destruct o as[res|]; [|injection E as<- <-;lia].
destruct res;try solve[injection E as<- <-;cbn[clock empty_locals set_locals];lia].
destruct(_&&_)%bool; [|injection E as<- <-;lia].
match type of E with context[evaluate(tail,?u')] =>destruct(evaluate(tail,u'))as[ret st]eqn:B end.
injection E as<- <-.
assert(Pres:need=true ->YZ u).
{ intro Needed;destruct(Arena eq_refl)as(hp&fp&sp&Ptr&Ord).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(Keep Needed _ _ _ _ L _ _ _ _ _ _ _ Fr A)as(_&Ot&Pt&_);exists hp,fp,sp;auto. }
match type of B with evaluate(_,?entry)=_=>specialize(Q entry _ _(YI _ _ _ _ A M)Pres B good)end.
cbn[clock set_var set_locals]in*;lia.
Qed.
Lemma Yan4 {F} dest tag slot handler f args m n: @Yamz F f m -> @YuA F handler n -> @Yamy F true(panLang.Call(Some(dest,Some(tag,(slot,handler))))f args) (1+m+n).
Proof.
intros P H s r t M Arena E good. rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]; [|injection E as<- <-;lia].
rewrite(proj1 M)in E. destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L; [|injection E as<- <-;lia].
destruct(clock s=? 0)eqn:Z; [apply N.eqb_eq in Z;lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o u]eqn:A.
assert(YYt:o<>Some panSem.TimeOut)by(intros ->;injection E as<- _;contradiction).
specialize(P _ _ _ _ L(set_locals ls(dec_clock s))_ _ M Arena A YYt). cbn[clock set_locals dec_clock set_clock]in P.
destruct o as[res|]; [destruct res|];try solve[injection E as<- <-;cbn[clock empty_locals set_locals];lia].
- destruct(negb _); [injection E as<- <-;lia|]. destruct dest as[[kind key]|]; [|injection E as<- <-;cbn[clock set_locals];lia].
destruct(is_valid_value _ _ _ _); [destruct kind|];injection E as<- <-;cbn[clock set_kvar set_var set_global upd_locals set_locals set_globals];lia.
- destruct(bool_decide _); [|injection E as<- <-;cbn[clock empty_locals set_locals];lia].
destruct(FLOOKUP _ _)as[shape|]; [|injection E as<- <-;lia]. destruct(_&&_)%bool; [|injection E as<- <-;lia].
match type of E with context[evaluate(handler,?u')] =>specialize(H u' _ _(YI _ _ _ _ A M)E good)end.
cbn[clock set_var set_locals upd_locals]in H;lia.
Qed.
End Qa4y.
Module Qa4z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ Qar Qad Qsg QaA QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT QaO Q53.
Import Ast.
Import Parameters.
Import Q7F Qa0X Qf0 Qa4y Qa1I Qew Qmk Qa0x Qaj Qdb Qiw QaO.
Definition Yan5:=fold_left Ya7O Ya9r(witness_steps|+ (strlit "_decode_witness_node_body",YaHv)).
Definition Yan6 f:=match FLOOKUP Yan5 f with Some n=>n|None=>0 end.
Lemma Yan7 {F} : @Yamz F(strlit "_decode_witness_node_body")YaHv.
Proof.
apply(Yan2 _[(strlit "db",One);(strlit "p",One);(strlit "n",One)] (Yh guestFn__decode_witness_node_body)One);[vm_compute;reflexivity|].
intros s r t M A E Nt;destruct(A eq_refl)as(hp&fp&sp&P&O).
refine(Ya9p _ _ _ _ r t E Nt).
eapply Ya9q;[|exact(YaHw s hp fp sp M P O)].
intros u Scan res z Run Good.
change(evaluate(Seq witness_scan(panLang.Return(Var Local(strlit "result"))),u)=(res,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,u))as[[exit|]v]eqn:Loop;[injection Run as<- <-;exact(Scan _ _ Loop Good)|].
pose proof(Scan _ _ Loop ltac:(discriminate))as Price;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(_<=?_)|];injection Run as<- <-;exact Price.
Qed.
Lemma Yan8 {F} : @frame_call F(strlit "scratch_mark").
Proof. eapply YaF6;[exact mark_lookup|];apply YaEx;apply(YgH _ Yh3);reflexivity. Qed.
Lemma Yan9 {F} (s t:state 64 F) :mapped s ->YZ s ->evaluate(panLang.Call(Some(Some(Global,strlit "ws"),None)) (strlit "alloc") [panLang.Const(n2w 40)],s)=(None,t) ->YZ t.
Proof.
intros M(hp&fp&sp&Ptr&O)E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;match type of E with context[lookup_code ?tab ?fn ?args]=>destruct(lookup_code tab fn args)as[[pc[ls sh]]|]eqn:L end;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
destruct(YAE _ _ _ _(dec_clock s)z hp fp sp _(proj1 M)Ptr O L B)as(-> &_&P&Ord&_).
exists(Yac hp(n2w 40)),fp,sp;split;[|exact Ord];unfold YaH;cbn[set_kvar set_global set_globals set_locals globals];rewrite !FLOOKUP_UPDATE;exact P.
Qed.
Lemma YanA {F} a e(s t:state 64 F) :mapped s ->YZ s ->evaluate(panLang.Store a e,s)=(None,t) ->YZ t.
Proof. intros _(hp&fp&sp&P&O)E;destruct(Ybr _ _ _ _ E)as[_ G];exists hp,fp,sp;split;[unfold YaH;rewrite G;exact P|exact O]. Qed.
Lemma YanB {F} g yes(s t:state 64 F) : (forall(a b:state 64 F),code a=Yi ->evaluate(yes,a)<>(None,b)) ->mapped s ->YZ s ->evaluate(If g yes panLang.Skip,s)=(None,t) ->YZ t.
Proof. intros No M A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(No s t(proj1 M)E)|rewrite evaluate_eqn in E;injection E as<-;exact A]. Qed.
Lemma YanC {F} f m n: @Yamz F f m ->m=n -> @Yamz F f n.
Proof. intros B<-;exact B. Qed.
Ltac ordinary_witness_price:=match goal with|- @YuA ?F ?p ?n=>let price:=eval vm_compute in(nested_quote witness_steps p)in lazymatch price with Some ?m=>eapply(Ya7N witness_steps(@Ya9k F)p m);vm_compute;reflexivity end end.
Ltac ordinary_witness_call:=match goal with|- @Yamz ?F ?f ?n=>let price:=eval vm_compute in(FLOOKUP witness_steps f)in lazymatch price with Some ?m=>apply Yan1;exact(Ya9k f m ltac:(vm_compute;reflexivity))end end.
Ltac keep_prefix:=first[apply Yan9|apply YanA|apply YanB;intros a b C;first[exact(fun E=>Y5S a b _ None C E I)|apply Y7w;reflexivity]].
Ltac wrapper_price inner:=first[apply Yan0;ordinary_witness_price|eapply scoped_decl;wrapper_price inner|eapply(Yan4 _ _ _ _ _ _ _ _);[exact inner|ordinary_witness_price] |eapply(Yan3 false);[exact inner|apply Yan0;ordinary_witness_price|intros Bad;discriminate Bad] |eapply(Yan3 true);[ordinary_witness_call|wrapper_price inner|intros _;first[apply Yan8|apply YaFd|apply YaFf]] |eapply(scoped_seq false);[wrapper_price inner|apply Yan0;ordinary_witness_price|intros Bad;discriminate Bad] |eapply(scoped_seq true);[apply Yan0;ordinary_witness_price|wrapper_price inner|intros _ s0 t0;keep_prefix]].
Ltac price_wrapper d params result inner:=eapply YanC;[apply(Yan2 _ params(Yh d)result);[vm_compute;reflexivity|unfold Yh;cbn[d body];wrapper_price inner]|vm_compute;reflexivity].
Theorem YanD {F} : @Yamz F(strlit "_decode_witness_node_mpt") (Yan6(strlit "_decode_witness_node_mpt")).
Proof. price_wrapper guestFn__decode_witness_node_mpt[(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)]One(@Yan7 F). Qed.
Theorem YanE {F} : @Yamz F(strlit "_decode_witness_node") (Yan6(strlit "_decode_witness_node")).
Proof. price_wrapper guestFn__decode_witness_node[(strlit "db",One);(strlit "p",One);(strlit "n",One)]One(@YanD F). Qed.
Theorem YanF {F} : @Yamz F(strlit "decode_witness_to_mpt") (Yan6(strlit "decode_witness_to_mpt")).
Proof.
eapply YanC.
2:shelve.
apply(Yan2 _[(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_decode_witness_to_mpt body].
eapply(Yan3 true);[ordinary_witness_call| |intros _;apply YaFd].
eapply(scoped_seq true);[apply Yan0;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply(Yan3 true);[ordinary_witness_call| |intros _;apply YaFf].
eapply(scoped_seq true);[apply Yan0;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply(Yan3 false).
- exact(@YanE F).
- apply Yan0. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
Theorem YanG {F} : @Yamz F(strlit "state_init") (Yan6(strlit "state_init")).
Proof.
eapply YanC.
2:shelve.
apply(Yan2 _[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] (Yh guestFn_state_init)One);[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_state_init body].
do 4(eapply(scoped_seq true);[apply Yan0;ordinary_witness_price| |intros _ s0 t0;keep_prefix]).
eapply(Yan3 false).
- exact(@YanF F).
- apply Yan0. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
End Qa4z.
Module Ql9.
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
Import QT QQ QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qk7 QJ.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import QcV Qa3e QmN Qk5 Qa4z Qar QxV.
Import list.
Definition YanH:=YnH(Yh guestFn_state_init) (Yan6(strlit "state_init")).
Lemma YanI {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_state_init)s ->mapped s ->YZ s) ->YbZ root start(Yh guestFn_state_init)YanH.
Proof.
intros Layout s r t k R M E Nt W.
pose proof(proj1 attempt_decls)as D.
set(args:=[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]).
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code Yi(strlit "state_init")vs=Some(Yh guestFn_state_init,(FEMPTY|++ZIP(List.map fst args,vs),One))).
{ unfold lookup_code;rewrite D;change[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]with args.
assert(Dist:ALL_DISTINCT(List.map fst args)=true)by reflexivity;rewrite Dist.
match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply YaK8);rewrite B end;reflexivity. }
pose proof(@YanG F vs _ _ One L s r t M(fun _=>Layout s R M)E Nt)as T.
pose proof(YajW _ s k(proj1(YajS _ _ _ _ D)) (proj1 M)W)as B.
rewrite E in B;cbn[snd]in B;unfold YanH,YnH;lia.
Qed.
End Ql9.
Module Quz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QaC QhC.
Import QJP Qbn Qao Qlv QaZ.
Import string.
Import mlstring.
Import Ast.
Import QT.
Definition YanJ:=match Yh guestFn_build_mpt_indexed with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While g b)_)))=>(g,b) |_=>(Const(n2w 0),panLang.Skip)end.
Definition YhA:=snd YanJ.
Definition YanK:=indexed_address(strlit "slice_arr") (strlit "i")16.
Lemma YanL {F} (s t:state 64 F):mapped s ->evaluate(YhA,s)=(None,t) ->exists w,eval s YanK=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(Yhn _ _ _ _ _ s t E)as(vs&p&ls&sh&val&z&u&Args&Look&Run&Tail&_).
destruct(Ya5 _ _ _ _ Tail)as(v&Call&_).
set(mid:=set_var(strlit "klen")val(set_locals(locals s)z))in*.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
match type of Call with context[extra.OPT_MMAP _ ?es]=>destruct(extra.OPT_MMAP(eval mid)es)eqn:All;[|discriminate Call]end.
change(extra.OPT_MMAP(eval mid) [Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");panLang.Load One YanK;panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])]=Some l)in All.
destruct(eval mid(panLang.Load One YanK))as[loaded|]eqn:Read.
2:{ cbn[extra.OPT_MMAP]in All;rewrite Read in All;destruct(eval mid(Var Local(strlit "m"))), (eval mid(Var Global(strlit "mpt_key_scratch"))), (eval mid(Var Local(strlit "klen")));discriminate All. }
assert(Map:mapped mid)by(exact(YI _ _ _ _ Run M)).
destruct(Ya7I false YanK mid loaded(proj2 Map)Read)as(w&A&Inside).
destruct(Ya7G mid(strlit "slice_arr") (strlit "i")16 _ A)as(base&idx&B&I&Eq);injection Eq as ->.
exists(Yg1 base idx 16);split;[|exact Inside].
unfold YanK;apply Yvy;unfold Ya,mid in*;cbn[set_var set_locals locals]in B,I;rewrite FLOOKUP_UPDATE in B,I;exact B||exact I.
Qed.
Definition YanM:=Yko 16.
Import QJ.
Theorem YanN {F} root(start:state 64 F)b:YbZ root start YhA b ->let g:=fst YanJ in let c:=YA(While g YhA)in YbZ root start(While g YhA) (c+(c+b)*YanM).
Proof.
intros Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+Y5u(strlit "slice_arr") (strlit "i")16 1 st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Yos YA g YhA(fun st k=>mapped st/\ reached root start(While g YhA)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YhA(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YD6 YhA eq_refl _ _ B).
- destruct(YanL(dec_clock st)u Map B)as(w&A&Inside).
destruct(Ya7G(dec_clock st) (strlit "slice_arr") (strlit "i")16 _ A)as(p&i&P&I&Eq);injection Eq as ->.
pose proof(YhI(strlit "slice_arr")YhA 0 eq_refl(dec_clock st)p P)as Fixed.
pose proof(YhI(strlit "i")YhA 1 eq_refl(dec_clock st)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ 16 Fixed Step),Ya9f.
unfold YanK,dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn[ValWord].
apply N.add_lt_mono_l,Ya26;[split;reflexivity||discriminate|exact Inside]. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Y5u,YanM,Yko;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Example trie_window_checked:YanM=1944059872.
Proof. vm_compute;reflexivity. Qed.
End Quz.
Module Qsx.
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
Import QT Qa8 Qao QN Qbx QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qk7.
Import list.
Import QJ Qk5 Quz.
Definition YanO:=YvT Yams(strlit "mpt_new").
Definition YanP f:=YaI YanO f.
Definition YanQ(update digest:N)f:=if bool_decide(f=strlit "mpt_set")then Some update else if bool_decide(f=strlit "mpt_root")then Some digest else YanP f.
Definition YanR row(g:exp 64)(body:prog 64):=Some((YA(While g body)+row)*YanM).
Definition YanS update digest:=7776239615+1944059872*(350488137400481480873+update)+digest.
Ltac reduce_trie_calls update digest:=change(YanQ update digest(strlit "heap_mark"))with(Some 2);change(YanQ update digest(strlit "heap_release"))with(Some 5);change(YanQ update digest(strlit "rlp_encode_word"))with(Some 350488137400481480848);change(YanQ update digest(strlit "mpt_new"))with(Some 100);change(YanQ update digest(strlit "mpt_set"))with(Some update);change(YanQ update digest(strlit "mpt_root"))with(Some digest).
Lemma YanT {F}:@Ydq F YanP.
Proof. exact(YLU Yams(strlit "mpt_new") (@Yamt F)). Qed.
Local Opaque YanP.
Lemma YanU {F} root(start:state 64 F)update digest:YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->Yhi root start(YanQ update digest).
Proof.
intros U R f ps p sh n D;unfold YanQ.
destruct(bool_decide(f=strlit "mpt_set"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;exact U. }
destruct(bool_decide(f=strlit "mpt_root"))eqn:C2.
{ apply bool_decide_spec in C2;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;exact R. }
intros Q;apply Ydr;exact(@YanT F f ps p sh n D Q).
Qed.
End Qsx.
Module Qyc.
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
Import QT Qa8 Qao QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ QrR.
Section OpenLoops.
Variable symbolic:exp 64->prog 64->option open_cost.
Fixpoint symbolic_loop_quote(env:mlstring->option open_cost) (p:prog 64):option open_cost:=Yamg(YA p) (match p with|Dec _ _ _ q=>symbolic_loop_quote env q|Seq a b=>Yamf(symbolic_loop_quote env a)(symbolic_loop_quote env b) |If _ a b=>Yame Yamd(symbolic_loop_quote env a)(symbolic_loop_quote env b) |DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>Yamf(env f)(symbolic_loop_quote env q) |panLang.Call _ f _=>env f|While g b=>symbolic g b|_=>Some(Y4y 0)end).
Theorem YanV loops prices env callee:(forall g b,YWb prices(symbolic g b)(loops g b)) ->(forall f,YWb prices(env f)(callee f)) ->forall p,YWb prices(symbolic_loop_quote env p)(normal_quote_using loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;apply Yami;try solve[exact(Yamh prices(Some 0))|apply Loops|apply IH|apply Yamk;apply IH|apply Yaml;apply IH|apply Yamk;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Yamk;[apply Calls|apply IH].
Qed.
End OpenLoops.
Definition YanW(loops:exp 64->prog 64->option N):=symbolic_loop_quote(fun g b=>option_map Y4y(loops g b)).
Lemma YanX loops prices env callee:(forall f,YWb prices(env f)(callee f)) ->forall p,YWb prices(YanW loops env p)(normal_quote_using loops callee p).
Proof. apply YanV;intros;apply Yamh. Qed.
End Qyc.
Module Qh2.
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
Import QT Qa8 QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Ql6.
Import list.
Import QoA QJ Qk5 Qe4 Qsx QoT Qmk Qbq.
Definition YanY:=List.map strlit["rlp_bytes_encoded_len";"rlp_word_encoded_len";"withdrawal_rlp_len";"block_rlp_length";"rlp_finish_list";"encode_withdrawal_rlp";"encode_execution_requests";"sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish";"sha256";"compute_requests_hash"].
Definition YanZ:=fold_left Ya7O YanY(Ya6t|+ (strlit "sha256",YaDE)).
Definition Yana:=Yamp YanZ.
Definition Yanb(trie:N)f:=if bool_decide(f=strlit "build_mpt_indexed")then Some trie else Yana f.
Import Qyc QrR.
Definition Yanc:=counted_loop_extra Yana 1.
Definition Yand trie:=normal_quote_using Yanc(Yanb trie) (Yh guestFn_payload_header).
Definition Yane f:=if bool_decide(f=strlit "build_mpt_indexed")then Some(0,[f])else option_map Y4y(Yana f).
Definition Yanf:=27726207308597639136739510229484723174299859.
Example header_structure:YanW Yanc Yane(Yh guestFn_payload_header)=Some(Yanf,[strlit "build_mpt_indexed";strlit "build_mpt_indexed"]).
Proof. vm_compute;reflexivity. Qed.
Lemma Yang trie:Yand trie=Some(Yanf+2*trie).
Proof.
assert(C:forall f,YWb(fun _=>trie) (Yane f) (Yanb trie f)).
{ intros f;unfold Yane,Yanb;destruct(bool_decide _);[|apply Yamh].
intros t[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
pose proof(YanX _ _ _ _ C _ _ header_structure)as H;unfold Yand;rewrite H;f_equal;change(Yanf+(trie+(trie+0))=Yanf+2*trie);lia.
Qed.
Lemma Yanh {F}:@Ydq F Yana.
Proof.
apply Yamq;apply(Yp4 Ya7O(@YPg F) (@Ya7P F)).
apply Ya4y;[apply Ya6u|exact YaDF].
Qed.
Lemma Yani {F} p:@loop_obligations Yanc F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold Yanc in Q;cbn[counted_loop_extra]in Q.
destruct(normal_quote_using _ Yana p)as[n|]eqn:B;[|discriminate].
exact(YaIU _ _ _ _ Q(YCj _ _(@Yanh F)_ _(YSG p)B)).
- destruct o as[[dst[[tag[v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque Yana.
End Qh2.
Module Qhj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbY Q3V QJ Qa8 QbM QN QT QaP Qak.
Open Scope N_scope.
Definition Yanj(processing:N)f:=if bool_decide(f=strlit "process_transaction")then Some processing else if bool_decide(f=strlit "decode_transaction")then Some YamP else None.
Lemma row_quote processing:Yda(Yanj processing)YdC=Some(26+YamP+processing).
Proof.
change(Some(14+(YamP+(1+(1+(1+((3+processing)+(1+(1+4))))))))=Some(26+YamP+processing));f_equal;lia.
Qed.
Lemma priced_row {F} root(start:state 64 F)processing:YbZ root start Yae processing ->YbZ root start YdC(26+YamP+processing).
Proof.
intro P;refine(YMu root start _ _ _ _ _(YSG _) (row_quote processing)).
intros f ps p sh n D;unfold Yanj;destruct(bool_decide(f=strlit "process_transaction"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yae,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;exact P. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:C2;[|discriminate].
apply bool_decide_spec in C2;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;apply Ydr,YamQ.
Qed.
Section LoopCredit.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable credit:state 64 F->N.
  Definition row_fixed:=30+YamP.
End LoopCredit.
Import GasLimit.
Section FundedLoop.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variables(available credit:state 64 F->N).
End FundedLoop.
End Qhj.
