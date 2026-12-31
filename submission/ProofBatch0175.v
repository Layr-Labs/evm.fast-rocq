From Candidate Require Import ProofBatch0174 ProofBatch0015 ProofBatch0016 ProofBatch0000 ProofBatch0001 ProofBatch0017 ProofBatch0158 ProofBatch0007 ProofBatch0006 ProofBatch0004 ProofBatch0010 ProofBatch0119 ProofBatch0014 ProofBatch0120 ProofBatch0154 ProofBatch0025 ProofBatch0155 ProofBatch0005 ProofBatch0042 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0040 ProofBatch0161 ProofBatch0159 ProofBatch0164 ProofBatch0172 ProofBatch0012 ProofBatch0028 ProofBatch0118 ProofBatch0024 ProofBatch0013 ProofBatch0026 ProofBatch0021 ProofBatch0023 ProofBatch0034 ProofBatch0036 ProofBatch0022 ProofBatch0032 ProofBatch0063 ProofBatch0019 ProofBatch0039 ProofBatch0018 ProofBatch0009 ProofBatch0029 ProofBatch0051 ProofBatch0087 ProofBatch0008 ProofBatch0011 ProofBatch0068 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0020 ProofBatch0052 ProofBatch0038 ProofBatch0076 ProofBatch0162 ProofBatch0077 ProofBatch0061 ProofBatch0045 ProofBatch0084 ProofBatch0075 ProofBatch0050 ProofBatch0058 ProofBatch0060 ProofBatch0047 ProofBatch0031 ProofBatch0049 ProofBatch0037 ProofBatch0140 ProofBatch0160 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0054 ProofBatch0085 ProofBatch0067 ProofBatch0112 ProofBatch0105 ProofBatch0093 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0135 ProofBatch0115 ProofBatch0132 ProofBatch0126 ProofBatch0111 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0139 ProofBatch0151 ProofBatch0103 ProofBatch0073 ProofBatch0055 ProofBatch0065 ProofBatch0128 ProofBatch0133 ProofBatch0129 ProofBatch0125 ProofBatch0070 ProofBatch0113 ProofBatch0134 ProofBatch0138 ProofBatch0046 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0053 ProofBatch0071 ProofBatch0130 ProofBatch0091 ProofBatch0089 ProofBatch0059 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0141 ProofBatch0106 ProofBatch0146 ProofBatch0094 ProofBatch0131 ProofBatch0142 ProofBatch0147 ProofBatch0152 ProofBatch0153 ProofBatch0083 ProofBatch0066 ProofBatch0030 ProofBatch0156 ProofBatch0145 ProofBatch0064 ProofBatch0171 ProofBatch0165 ProofBatch0173 ProofBatch0033 ProofBatch0163 ProofBatch0086 ProofBatch0048.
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
From Galette.cakeml.compiler.backend Require backend_common stackLang wordLang stack_rawcall word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang stack_alloc data_to_word word_to_word lab_to_target wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordSem stackSem stackProps labSem targetSem labProps backendProps targetProps.
From Galette.cakeml.compiler.backend.proofs Require stack_rawcallProof stack_allocProof stack_removeProof stack_namesProof stack_to_labProof word_gcFunctions lab_filterProof backendProof word_simpProof data_to_word_gcProof.
From InitE.Compilation Require Stack FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig RawCalls StackAllocation StackRemoval StackNames Sections Frontend FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word panLang pan_simp pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel BaselineArtifactLayout Challenge NatE Observations Parameters SourceOrder SourceAllocation.
From InitE.Guest Require HostMemory GasLimit Ast Basic.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require state_rel gc comp_semantics.
From Stdlib Require Setoid Lia ZArith List Bool.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapCopyChecked BootstrapInstalledMemory NativeEntryResources PackedWordMemory InstallationDomains SourceMemoryInstallation BootstrapMemory BaselineCertificate.
From InitE.Target Require RegisterNameFacts Configuration.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.num.extra_theories Require bit.
Module Qdva.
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
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.
Import stack_rawcallProof.
Definition ds:=snd(snd(snd Stack.stackResult)).
Definition idx:=collect_info ds LN.
Import Qdu7.
Definition approved:=List.forallb(fun t=>Yliw idx(fst t) (snd t))ds.
Eval vm_compute in List.map fst(List.filter(fun t=>negb(Yliw idx(fst t) (snd t)))ds).
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
End Qdva.
Module Qdvb.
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
Import Qa4N.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4Z.
Import Qa4a.
Import stackSem.
Import ExactAllocation.
Import Qa4f Qa3y Qa4g AllocationInit Qa4h.
Import Qa4i.
  Import QdNn Qdu4 Qdu5.
Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmb allocated out events n ->exists fuel wr v,fuel<=2*n+10/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\ YWc wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(Qdu5.priced_entry ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens Yliu eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))as(extra&v&z&cost&exec&nz1&nz2&post).
change(extra<=k+10)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.
Theorem guest_half_entry {c} (t:stackSem.state 64 c HostMemory)k r u:stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) -> (forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock k t)=(r,u) ->r<>Some stackSem.Error ->exists fuel v,2*fuel<=3*k/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok. rewrite<- RawCalls.rawCalls_eq.
eapply QdvZ.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof Qdva.approved_ok as G.
unfold Qdva.approved in G;rewrite List.forallb_forall in G.
exact(G(d,p)H).
Qed.
Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) -> (forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmb allocated out events n ->exists fuel wr v,fuel<=3*n+15/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\ YWc wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(guest_half_entry t k _ u codeT Empty run ok)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmb allocated out events n ->exists fuel wr v,fuel<=3*n+15/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\ YWc wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalT rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem renamed_run_word {c} co rename_oracle bm space nregs lens(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in let removed:=stack_namesProof.make_init YQk(fromAList StackRemoval.removed)rename_oracle s in let before:=stack_removeProof.make_init_any YIq YDN bm space oracle false(asm.addr_offset ac)YzA(fromAList StackAllocation.allocated)removed in let t:=guest_raw_input co before in stack_removeProof.discharge_these false(asm.addr_offset ac)YIq YDN YzA bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->code s=fromAList StackNames.renamed ->compile_oracle s=(I ## (stack_names.compile YQk ## I)) ∘ rename_oracle -> ~use_alloc s -> ~use_store s -> ~use_stack s ->state_rel.state_rel ac nregs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Ykmb allocated out events n ->exists fuel wr v,fuel<=3*n+15+1/\ stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YWc wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YVf(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YVf raw).
{ apply YalX;[apply YalV,guest_allocation_entries|exact empty|apply stack_removeProof.make_init_any_stack_limit|eapply YalY;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YVf(regs raw)raw=before).
{ apply YalW; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|unfold YVf;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YVf(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End Qdvb.
Module Qdvc.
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
Import Qa3i Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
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
Import Qa45 Qa46.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qa4p Qmo.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdNn.
Import QdOB.
  Import QdOD Qdvb.
Theorem word_renamed_runs:forall n,word_inputs n ->renamed_run_budget(3*n+15+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k&r&u&bound&E&outcome&trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=3*n+15+1/\ stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YWc wr out/\ events=io_events(stackSem.ffi v)).
2:{ destruct goal as(fuel&wr&v&B&E1&O&_);exists fuel;split;[exact B|exists wr,v;exact(conj E1 O)]. }
apply(renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs[]w(named_start input ms)out events n).
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- change(state_rel.state_rel ac CompilerConfig.regs 0 0(wordSem.set_code(fromAList WordPipeline.optimized)w) (compiled_stack_start input ms) []0).
exact(eq_ind_r(fun a=>state_rel.state_rel ac CompilerConfig.regs 0 0 a(compiled_stack_start input ms) []0) (installed_word_stack_relation input ms R)restored).
- exact(eq_ind_r(fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location)safe restored).
- rewrite restored. exact cost.
Qed.
End Qdvc.
Module Qdvd.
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
Import Qa4J.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4M Qa4K.
Import FrontendWords.
Import Qa4N Qa4O.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4a.
Import stackSem.
Import ExactAllocation.
Import AllocationInit.
Import Qa4i.
Import QdO7 QdO8 QdO9.
  Lemma loop_budget_at_clock input mem target_mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEN input mem)) ->Yknc input out cap ->sourceBehaviour input=Terminate out events ->exists fuel r u,fuel<=29*SUC cap/\ loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yaku input mem fuel target_mem)=(r,u) /\ Yakv r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Yknf input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdvY.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YEN input mem)) ->loop_to_wordProof.state_rel(Yaku input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->Yknc input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=29*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\ YWc r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=Yaku input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Yakv]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.
Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YEN input mem)) ->loop_to_wordProof.state_rel(Yaku input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->Yknc input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=29*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\ YWc r out/\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)as(k&r&u&budget&run&answer&events_ok).
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)as(v&compiled&clk&trace&depth).
exists k,r,v;split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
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
Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.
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
Import Qa4i.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4J Qa4K Qa4N.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4o Qmo.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdOD QdO7.
  Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Yknc input out C.
Theorem clock_word_inputs C:covered_clock C ->word_inputs(29*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YVf));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y5s w out events C Yalc(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.
End Qdvd.
Module Qdve.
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
Import Qa4F Qa4J.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QdO7 QdO8 QduG QduH QdvQ Qdtv QdvT QdvW.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Ylj5).
Proof.
apply fmap_ext;intro f;unfold billed,Ylj5;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem loop_run_at_clock input mem target_mem out events cap(base:N) : (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YEN input mem)) ->Yknc input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap in exists ck r u,ck<=guest_entry_grade input mem k/\ evaluate(loopLang.Call None(Some first_name) []None,set_clock(k+ck) (metered_initial input mem base target_mem))=(r,u) /\ Yakv r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yknf input mem out events cap source_mem priced src)as(r&u&E&O&obs).
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YEN input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YJX s)=(r,YJX u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YJX s)t Yakr LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel Yakr(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YEN input mem)))) (fromAList Ylj6)).
rewrite Yakp,simplified_billed;exact Ylj8.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yaks in run.
exists ck,(nc_res r),final;split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m,set_clock(clock(set_clock j z)+m)(set_clock j z)=set_clock(j+m)z)by reflexivity.
unfold t in run;rewrite reset in run. exact run. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End Qdve.
Module Qdvf.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJR.
  Local Opaque item_cost.
Lemma scalar_item_decl:Yj1(strlit "hdr_uint_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]).
Proof. look_up. Qed.
Theorem scalar_item_ok F:@spec_ok F(strlit "hdr_uint_field") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_hdr_uint_field,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "hdr_uint_field",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YVc(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YhwV|apply specs_nil]]. Qed.
Theorem wide_work F:@Yb9 F YF(Yh guestFn_hdr_u256_field)field_cost.
Proof.
refine(YqD F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_hdr_u256_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YAo in H;cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YVc]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb9 F YF(Yh guestFn_hdr_word_field)field_cost.
Proof.
refine(YqD F scalar_specs 60 _(List.map strlit["arr";"i"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_hdr_word_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YAo in H;cbn[word_cmp]in H;rewrite Yqv in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye0(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End Qdvf.
Module Qdvg.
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
Import QaR Qe3 QU QaA QbY Qap QT QN QQ Qbu QdW QsF QBL QB1 QDW QEM QdJC QdIq QbQ QJ Qjf Qrj QaHV QaHU Qbc QaHR QaO QaHX QaHW QaHY QaHS Qyf Qmz QaHK Qb5 Qbe QoO.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Import QdJi QdJQ Qdvf.
Lemma YlkA:Yj1(strlit "hdr_word_field") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field)One.
Proof. look_up. Qed.
Lemma YlkB:Yj1(strlit "hdr_u256_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field)quad.
Proof. look_up. Qed.
Definition YlkC:=YkNf(header_table|+ (strlit "hdr_word_field",field_cost) |+ (strlit "hdr_u256_field",field_cost)) (strlit "decode_header").
Lemma YlkD F:@Ydp F(YaN YlkC).
Proof.
unfold YlkC;apply YkNh.
exact(YlN _ _ _ _ _ _(YlN _ _ _ _ _ _(YkY9 F)YlkA(word_work F))YlkB(wide_work F)).
Qed.
Definition step_price:N:=Eval vm_compute in match Ydr(YaN YlkC)Yc1p with Some n=>n|None=>0 end.
Print step_price.
Lemma YlkE F:@Yb9 F YF Yc1p step_price.
Proof. refine(YeF _(YlkD F)_ _ _);vm_compute;reflexivity. Qed.
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc2H Yc1p step_price 256+YkYB)).
Lemma parse_work {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qb5.Ybr s Yc1m parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply YpU;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(YyC Yc1o Yc28 en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc25 in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc2I _ _ Inc Stay(YlkE F)en z 0 n out j M(YaT _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc2H;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(YkYC z n(YI _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaO.Ybf(strlit "n")Yc1o eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(Yc2O Yc2T+Yc2X(strlit "hs")8 Yc2U(Yc2X(strlit "hashes")32 Yc1m parse_grade)).
Theorem headers_work F:@Yb9 F YF headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc2T Yc2V)in E,W.
refine(YyC Yc2T Yc2V s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc2N F Yc2T(Yc2O Yc2T)eq_refl s r t k M).
- intros u G;destruct(Yc2Z _ _ G)as(n& -> &N&Cap).
apply(Yc2Y _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc2Y _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.
Definition headers_price:=Eval vm_compute in headers_grade.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Print headers_price.
End Qdvg.
Module Qdvh.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu Qfy QdW QsF QBL QB1 QDW QEM QdJC QdJE QdIq Qa0B QJ Qjf QdJh Qrj QaEY QaEZ QaHZ Qbe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdJi QdVM.
Definition YlkF f:=if bool_decide(f=strlit "htab_set")then Some YL2 else if bool_decide(f=strlit "keccak256")then Some sharp_most else None.
Lemma YlkG F:@Ydp F YlkF.
Proof.
intros f ps p sh n D;unfold YlkF.
destruct(bool_decide _)eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-].
assert(S:Yj1(strlit "htab_set") [(strlit "t",One);(strlit "key",One);(strlit "value",One)] (Yh guestFn_htab_set)One)by look_up.
rewrite S in D;injection D as _<- _;exact(YVW F). }
destruct(bool_decide(f=strlit "keccak256"))eqn:A;[|intros Bad;discriminate Bad].
apply bool_decide_spec in A;subst f;intros[= <-];rewrite YkY8 in D;injection D as _<- _;exact(YkW4 F).
Qed.
Definition row_price:=Eval vm_compute in match Ydr YlkF(snd YG5)with Some n=>n|None=>0 end.
Lemma row_work F:@Yb9 F YF(snd YG5)row_price.
Proof. refine(YeF _(YlkG F)_ _ _);vm_compute;reflexivity. Qed.
Definition rows_extra(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc2d else(YF(While g b)+row_price)*YjW 16)|_=>None end.
Definition database_quote:=normal_quote_using rows_extra YkYD(Yh guestFn_nodedb_build).
Definition database_price:N:=Eval vm_compute in match database_quote with Some v=>v|None=>0 end.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_work F:let g:=fst YG5 in let b:=snd YG5 in @Yb9 F YF(While g b) (YF(While g b)+(YF(While g b)+row_price)*YjW 16).
Proof.
apply(Ybmv _ _(strlit "slice_arr")(strlit "i")16 1 false row_price); [apply Ybmw|reflexivity|reflexivity|split;reflexivity||discriminate|exact(row_work F)].
Qed.
Lemma database_from F n:database_quote=Some n ->@Yb9 F YF(Yh guestFn_nodedb_build)n.
Proof.
intro Q;refine(@YBz F rows_extra YkYD(YkYE F)_ n _ Q).
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@Yc2e F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@Yb9 F YF(Yh guestFn_nodedb_build)database_price.
Proof. exact(database_from F _ database_checked). Qed.
Print database_price.
End Qdvh.
Module Qdvi.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QEM QdJC QdIq QbQ Qa4y Qmg Qa0B QtU QJ Qjf Qrj QaHK Qbe QdJB QdJi QdJR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QcO Qgr QdQi.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some Qdvg.headers_price else if bool_decide(f=strlit "header_hash")then YaN header_table f else if bool_decide(f=strlit "nodedb_build")then Some Qdvh.database_price else Ykyj f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y4u(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamV si ph eb f.
  Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+Qdvg.headers_price-2*QdJi.database_price+2*Qdvh.database_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YVH(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamG;intros t[= <-];unfold open_value,fast_pending,YamV;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:Ydr(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YamL _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F:@Ydp F fast_static.
Proof.
intros f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(Qdvg.headers_work F)as H;rewrite Qdvg.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(YkY9 F _ _ _ _ _ D).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(Qdvh.database_work F). }
exact(Ykyq F _ _ _ _ _ D).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:Yb0 root start YAk vh ->Yb0 root start(Yh guestFn_state_init)si ->Yb0 root start(Yh guestFn_payload_header)ph ->Yb0 root start(Yh guestFn_execute_block)eb ->Yb0 root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YND root start _(fast_phase_prices vh si ph eb)_ _ _(YSo _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply YdP;exact(fast_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem YlkH vh:Yjq YAk vh ->phase_ok Attempt(fast_attempt_rest+vh).
Proof. intro V;refine(Ybn _ _ _(Yae _ _ Ygi V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(fast_reached_attempt _ _ vh a b c Vh A B C). Qed.
End Qdvi.
Module Qdvj.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp Qdtq QdrQ Q7U.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlkI:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Section Tails.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition YlkJ(count len:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\w2n count<=w2n len/\a<=500+count_steps(w2n len)+540*w2n i.
Theorem YlkK:spec_ok(strlit "rlp_list_to_slices")YlkI.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)(QdrQ.YleD)eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost in*;try solve[apply Hx].
all:match goal with K:_<=count_steps _,Sz:w2n ?n<=Ykt ?p0 0 ?b0|-goes _ _(While _ _)_ _ _ _ _ _ _=>pose proof(N.le_trans _ _ _ Sz(Yle2 p0 b0));apply Yle3 in K;apply(Ye0(YlkJ n len))end.
{ eexists _,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;[assumption|lia]]. }
intros l u c(o&i&arr&q& -> &Li&Ln&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[apply Hx].
all:try solve[apply Hr;[assumption|lia]].
all:match goal with|-context[YlkJ ?n _]=>assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia)end.
all:eexists _,_,_,_;split;[reflexivity|rewrite E;split;[lia|split;[assumption|lia]]].
Qed.
  Definition key_step:N:=2600+copy_most.
Definition row_specs:specs:=[(strlit "rlp_list_to_slices",YlkI);(strlit "alloc",Yfq 84);(strlit "memcpy",guarded fits copy_price YkQ9); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma row_specs_ok:@specs_ok F row_specs.
Proof.
apply specs_cons;[exact YlkK|].
apply specs_cons;[apply(QBL.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQC|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]].
Qed.
End Tails.
Ltac els:=match goal with| |- context[EL 0(?a::?r)]=>change(EL 0(a::r))with a| |- context[EL 1(?a::?b::?r)]=>change(EL 1(a::b::r))with b| |- context[EL 2(?a::?b::?c::?r)]=>change(EL 2(a::b::c::r))with c end;cbv iota beta.
Ltac freed Hx:=repeat first[progress look|els|progress unfold field,guarded,YlkI|pairs|open_guard|settle|short_copy|solve[apply Hx]].
End Qdvj.
Module Qdvk.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp Qdtq QdrQ Q7U Qdvj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Tails.
Variable F:Type.
Definition YlkL:prog 64:=match Yh guestFn_decode_access_list with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))) )_)))=>q|_=>panLang.Skip end.
Definition YlkM n:N:=5000+count_steps n+(540+key_step)*n.
Definition walking(E:env)n c a0(l:env)(_:world)(a:N):Prop:=exists j:word 64,w2n j<=w2n(n:word 64) /\l=upd(strlit "j")(ValWord j)E/\a<=a0+c*w2n j.
Theorem YlkN a0 n w:forall kx:N ->Prop,(forall k,kx k) ->goes row_specs 60 YlkL[(strlit "sl",panSem.RStruct[ValWord a0;ValWord n])]w 0 kx(fun _ _ _=>True) (fun _ _ k=>k<=YlkM(w2n n)) (fun _ _ _=>True).
Proof.
intros kx Hx;unfold YlkL,guestFn_decode_access_list,row_specs;cbn[Yh body].
freed Hx.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(strlit "slots",panSem.RStruct[_;panSem.Val(Word ?m)])]=>assert(Few:w2n m<=w2n n)by assumption;assert(Start:a<=2000+count_steps(w2n n)+540*w2n m)by(unfold after in*;lia);revert Start;generalize a;intros a1 Start;apply(Ye0(walking E m key_step a1));[exists(n2w 0);split;[change(w2n(n2w 0:word 64))with 0;lia|split;[reflexivity|lia]]|]end end.
intros l u b(j&Lj& -> &Pay);match type of Lj with _<=w2n ?x=>rename x into m end;reduce;split;[apply Hx|split;intro G].
all:freed Hx.
1:{ tests;assert(E:w2n(j+n2w 1)%w=w2n j+1)by(apply YXE;pose proof(Ykd m);lia).
exists(j+n2w 1)%w;split;[rewrite E;lia|split;[reflexivity|rewrite E;unfold after,key_step in*;lia]]. }
all:unfold after,YlkM,key_step in*;nia.
Qed.
Definition YlkO:prog 64:=match Yh guestFn_decode_authorizations with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _ q)))_)))=>q|_=>panLang.Skip end.
Definition YlkP n:N:=70000+count_steps n+540*n.
Theorem YlkQ f a0 n z w:forall kx:N ->Prop,(forall k,kx k) ->goes row_specs 60 YlkO[(strlit "it",panSem.RStruct[ValWord f;ValWord a0;ValWord n;ValWord z])]w 0 kx(fun _ _ _=>True) (fun _ _ k=>k<=YlkP(w2n n)) (fun _ _ _=>True).
Proof.
intros kx Hx;unfold YlkO,guestFn_decode_authorizations,row_specs;cbn[Yh body].
freed Hx.
all:unfold after,YlkP in*;lia.
Qed.
End Tails.
End Qdvk.
Module MappedSelectedCopy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qyt QaO QbH.
Import asm.
Import QrP Qd6 QO6 Qci QO2 QG QsY QzX QPC Qof Qaq Qsu Qli QbJ QPu QaB QZ Qep Qao Qya Qak QBm Qhg Qaj QbK.
Import list.
Import QQ QGv QRH QbL Qcw Qr6 Qc1 QFl QgZ QUU Qjk QEN QdJ Qbo QY Qa5 QtV QdQ QbU QQ2 Qr8 QjO QgB Qaj Qab QaB.
Import QaU Qcl Qag Qbz QuV Qco Qj5.
Import Qa9B QnE FrameIterationWork Qbd QaF.
Import Qa9C QCi.
Import Qbm QFR Qa9E Qa9F Qa9G Q35 QfE Qa9H Qa3 Qh7 QfS Qcd QsH Qc2 Qjb Qea Qbn Qao QaH Qam QbR.
Import lemmas.
Import QqB QeT Qbb Qakg Qa3D Qc8 QlW Qye QaY QaB Qap QaA QbY QAz Qb5 QhT QA4.
Lemma normal_bind_grades {F} name sh f es p(s t:state 64 F)k:evaluate(DecCall name sh f es p,s)=(None,t) ->source_work YF(DecCall name sh f es p)s=Some k ->exists vs b ls rt val z u i j,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YF b(set_locals ls(dec_clock s))=Some i/\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ source_work YF p(set_var name val(set_locals(locals s)z))=Some j/\ k=YF(DecCall name sh f es p)+(i+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;try discriminate E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r as[| | | |val| |]|];try discriminate E.
destruct(_&&_)%bool;try discriminate E;destruct(evaluate(p,_))as[o u]eqn:P in E;injection E as ->End.
destruct(YaD YF b(set_locals ls(dec_clock s)))as(i&I).
destruct(YaD YF p(set_var name val(set_locals(locals s)z)))as(j&J).
rewrite I,J in W;injection W as<-;exists vs,b,ls,rt,val,z,u,i,j;repeat split;assumption.
Qed.
Import Ql3 Qaz Qakv QaDB QUk Q9l Qc8.
Import Parameters.
Local Opaque Yi evaluate.
End MappedSelectedCopy.
Module Qdvl.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qc8 QhI QZ.
Import Parameters SourceSemantics.
Import QYB Qad ProtectedGlobal.
Import Q7U QWH Qa6 QnP.
Import Qa0a QxW QaWP Qas QcFu QcFw Qap QaA QbY Qe3 QaR QdW QhL QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj Qdvk.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma YlkR {F} g eid arg tail(s t:state 64 F)k:evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->source_work YF(Seq(If g(Raise eid arg)panLang.Skip)tail)s=Some k ->exists h,eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(None,t) /\source_work YF tail s=Some h/\k=1+((YF(If g(Raise eid arg)panLang.Skip)+1)+h).
Proof.
intros E W0;destruct(Yhl8 _ _ _ _ _ _ E)as(Z&Tail).
destruct(YQv _ _ _ _ _ E W0)as(u&j&h&G&J&Run&H& ->).
assert(Eq:evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn[ValWord];rewrite(proj2(bool_decide_spec _)eq_refl);cbn[negb];rewrite evaluate_eqn;reflexivity. }
rewrite Eq in G;injection G as<-;exists h;split;[exact Z|split;[exact Tail|split;[exact H|]]].
assert(Ij:source_work YF(If g(Raise eid arg)panLang.Skip)s=Some(YF(If g(Raise eid arg)panLang.Skip)+1)).
{ rewrite YaW;cbn[work_layer];rewrite Z;cbn[ValWord];rewrite(proj2(bool_decide_spec _)eq_refl);cbn[negb];rewrite ?YaW;cbn[work_layer];reflexivity. }
rewrite Ij in J;injection J as<-;lia.
Qed.
Lemma YlkS f n:Yle4 f n<=count_steps(w2n n).
Proof. unfold Yle4;destruct(decide _);lia. Qed.
Lemma count_mono a b:a<=b ->count_steps a<=count_steps b.
Proof. unfold count_steps,count_rate;lia. Qed.
Lemma one_name {F}(s:state 64 F)x v:FLOOKUP(locals s)x=Some v ->env_is s[(x,v)].
Proof. intros H y v0 u;cbn[assoc];destruct(YdD y x)as[->|D];[intros[= <-];rewrite H;intros[= <-];reflexivity|discriminate]. Qed.
  Theorem entry_head {F}(s t:state 64 F)hp fp sp i arr cnt lo hi sh q k:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Ysv s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(DecCall(strlit "it")sh(strlit "rlp_item")YhlA q,s)=(None,t) ->source_work YF(DecCall(strlit "it")sh(strlit "rlp_item")YhlA q)s=Some k ->exists f a n x(z u:state 64 F)h n1,evaluate(q,set_var(strlit "it")(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x])(set_locals(locals s)z))=(None,u) /\ source_work YF q(set_var(strlit "it")(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x])(set_locals(locals s)z))=Some h/\ k<=1100+count_steps(w2n n)+h/\lo<=w2n a/\w2n a+w2n n<=hi/\ mapped z/\YaH z n1 fp sp/\YbA n1 fp sp/\w2n hp<=w2n n1.
Proof.
intros M Ptr O I Lst Desc Ic Hi E W0.
pose proof(w2n_lt hp)as Hfit.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ E W0)as(vs&pc&ls&rt&val&z&u&j&h&Args&Look&Call&J&Body&H& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhl9 0)=Some(ValWord(Yn3 arr i))).
{ cbn[Yhl9 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yn3,YgW.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhl9 8)=Some(ValWord(Yn3 arr i+n2w 8)%w)).
{ cbn[Yhl9 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yn3,YgW.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold YhlA in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhl9 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhl9 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yhi _ _ _ R)as(a0& ->);destruct(Yhi _ _ _ S)as(b0& ->).
pose proof(Ym0 _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(Ym0 _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAp src bytes val hi(YaAo src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as Hb;unfold sourceBase in Hb;lia).
destruct(YbBP(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
pose proof Look as Known;unfold lookup_code in Known;rewrite item_known in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call,J end.
pose proof(run_paid F _ _ _ _ _ c1 z[ValWord src;ValWord bytes]_ j(fun v k=>exists f a n x,v=panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x] /\k<=1000+Yle4 f n) (Yle9 F)item_known M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n x w' k Hk=>ex_intro _ f(ex_intro _ a(ex_intro _ n(ex_intro _ x(conj eq_refl Hk))))))Call J)as(f0&a0&n0&x0&Result&Jb).
injection Result as<- <- <- <-.
pose proof(YlkS tag size)as Lp.
exists tag,payload,size,total,z,u,h,n1;split;[exact Body|split;[exact H|split;[|split;[lia|split;[lia|split;[exact M1|split;[exact P1|split;[exact O1|exact G1]]]]]]]].
assert(St:YF(DecCall(strlit "it")sh(strlit "rlp_item")YhlA q)<=100)by(clear;unfold YF,YhlA,Yhl9;cbn[operand_steps List.fold_right N.eqb];vm_compute;discriminate).
lia.
Qed.
Import Q52 QhP Qad QsF QdIn QdZV QdZq.
Definition list_len:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word j)]=>(forall k,kx k) /\ forall a n w' k,k<=1300+count_steps(w2n n) ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Definition YlkT:specs:=[(strlit "rlp_item",item_paid)].
Lemma YlkU F:@specs_ok F YlkT.
Proof. apply specs_cons;[exact(Yle9 F)|apply specs_nil]. Qed.
Theorem YlkV F:@spec_ok F(strlit "tx_list_item")list_len.
Proof.
apply(body_ok F YlkT 60 _ _ _ _ _(YlkU F)YhlE eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_tx_list_item;open_step;unfold YlkT,item_paid;look;unfold after in*;try solve[apply Hx].
all:repeat els;repeat split;intros;try solve[apply Hx].
all:apply Hr;match goal with|-context[count_steps(w2n ?n)]=>match goal with K:_<=1000+Yle4 ?f n|- _=>pose proof(YlkS f n);lia end end.
Qed.
Definition YlkW n:N:=80000+2*count_steps n+540*n.
Theorem YlkX {F}(s t:state 64 F)hp fp sp i arr cnt lo hi sh e g k:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Ysv s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->let row:=DecCall(strlit "it")sh(strlit "rlp_item")YhlA(Seq(If g(Raise e(panLang.Const(n2w 20)))panLang.Skip)YlkO)in evaluate(row,s)=(None,t) ->source_work YF row s=Some k ->k<=100+YF(If g(Raise e(panLang.Const(n2w 20)))panLang.Skip)+YlkW(hi-lo).
Proof.
intros M Ptr O I Lst Desc Ic Hi row E W0.
destruct(entry_head s t hp fp sp i arr cnt lo hi sh _ k M Ptr O I Lst Desc Ic Hi E W0)as(f&a&n&x&z&u&h&n1&Body&H&Le&Lo&Up&M1&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in*end.
destruct(YlkR _ _ _ _ _ _ _ Body H)as(h1&_&Body1&H1& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord f;ValWord a;ValWord n;ValWord x]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(goes_sound row_specs 60(row_specs_ok F)YlkO st1 _ _ 0 _ _ _ _ M1(one_name st1 _ _ Ia) (YEC _ st1) (YlkQ f a n x _(fun _=>True)(fun _=>Logic.I))_ _ _ Body1 ltac:(discriminate)H1)as Out.
cbn[outcome]in Out;destruct Out as(? & ? &_&_&Q);rewrite N.add_0_l in Q.
pose proof(count_mono(w2n n)(hi-lo)ltac:(lia));unfold YlkP,YlkW in*;lia.
Qed.
  Lemma YlkY a b:a<=b ->YlkM a<=YlkM b.
Proof. intro H;unfold YlkM;pose proof(count_mono a b H);pose proof(N.mul_le_mono_l a b(540+key_step)H);lia. Qed.
Definition YlkZ n:N:=20000+4*count_steps n+YlkM n.
Theorem Ylka {F}(s t:state 64 F)hp fp sp i arr cnt lo hi k:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Ysv s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(YGX,s)=(None,t) ->source_work YF YGX s=Some k ->k<=YlkZ(hi-lo).
Proof.
intros M Ptr O I Lst Desc Ic Hi E W0;pose proof(w2n_lt hp)as Hfit.
assert(Shape:exists sh1 e1 a1 sh2 e2 a2 sh4,YGX=DecCall(strlit "it")sh1(strlit "rlp_item")YhlA(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1(panLang.Const a1))panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2(panLang.Const a2))panLang.Skip) (DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)] (DecCall(strlit "sl")sh4(strlit "tx_list_item")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 1)]YlkL))))))by(do 7 eexists;reflexivity).
destruct Shape as(sh1&e1&a1&sh2&e2&a2&sh4&Shape);rewrite Shape in E,W0;clear Shape.
destruct(entry_head s t hp fp sp i arr cnt lo hi _ _ k M Ptr O I Lst Desc Ic Hi E W0)as(tag&payload&size&total&z&u&h&n1&Body&H&Le&Lo&Up&M1&P1&O1&G1).
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in*end.
destruct(YlkR _ _ _ _ _ _ _ Body H)as(h1&_&Body1&H1& ->);clear Body H.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body1 H1)as(vs2&pc2&ls2&rt2&val2&z2&u2&j2&h2&Args2&Look2&Call2&J2&Body2&H2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycls c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
assert(Room2:w2n cnt2*16<dimword 64)by(destruct(YbBD c2 z2 n1 fp sp _ M1 P1 O1 Call2)as(cc&Eq&Cb&_);injection Eq as<-;change(w2n cnt2<=1944059872)in Cb;change(dimword 64)with 18446744073709551616;lia).
destruct(YaGU c2 z2 n1 fp sp _ M1 P1 O1 Call2)as(cc&Eq&Fr);injection Eq as<-;destruct(Fr Room2)as(Lim&P2&O2&_&_);clear Fr.
pose proof(run_paid F _ _ _ _ _ c2 z2[ValWord payload;ValWord size]_ j2(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1000+count_steps(w2n size)+540*w2n n) (YlkK F)slices_lookup M1 eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k _ Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Call2 J2)as(aa&nn&Eq&Pay2);injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in*end.
destruct(YlkR _ _ _ _ _ _ _ Body2 H2)as(h3&G2&Body3&H3& ->).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 1 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p1&b1& (Dp&Dn) &L0&_&S0).
change(w2n(n2w 2:word 64))with 2 in*.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body3 H3)as(vs3&pc3&ls3&rt3&val3&z3&u3&j3&h4&Args3&Look3&Call3&J3&Body4&H4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
rewrite C2 in Look3.
set(limit:=Yac n1(n2w(2*16)))in*.
pose proof(proj1(proj2 O2))as Top;change scratchStart with 2952790016 in Top.
assert(Cell:w2n(Yn3 n1(n2w 1))=w2n n1+16).
{ change(Yn3 n1(n2w 1))with(n1+n2w 16)%w;rewrite sum_value;change(w2n(n2w 16:word 64))with 16;[reflexivity|unfold wrap;lia]. }
assert(Cell8:w2n(Yn3 n1(n2w 1)+n2w 8)%w=w2n n1+24).
{ rewrite sum_value;rewrite Cell;change(w2n(n2w 8:word 64))with 8;[lia|unfold wrap;lia]. }
destruct(YbBP(strlit "tx_fixed_bytes")_ pc3 ls3 rt3(set_locals ls3(dec_clock st2))z3 _(Yn3 n1(n2w 1))ltac:(vm_compute;reflexivity)Look3 M2 Call3 _ _ _ P2 O2 ltac:(lia))as(n3&P3&O3&G3&Mem3).
destruct(YbBP(strlit "tx_fixed_bytes")_ pc3 ls3 rt3(set_locals ls3(dec_clock st2))z3 _(Yn3 n1(n2w 1)+n2w 8)%w ltac:(vm_compute;reflexivity)Look3 M2 Call3 _ _ _ P2 O2 ltac:(lia))as(_&_&_&_&Mem8).
pose proof(YI _ _ _ _ Call3 M2)as M3.
pose proof Look3 as Known;unfold lookup_code in Known;rewrite Yad0 in Known;destruct(_&&_)%bool in Known;[injection Known as<- <- <-|discriminate Known].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3,J3 end.
pose proof(run_paid F _ _ _ _ _ c3 z3[ValWord n1;ValWord(n2w 0);ValWord(n2w 20)]_ j3(fun _ k=>k<=2000) (fixed_item_ok F)Yad0 M2 eq_refl eq_refl(fun w=>conj(fun _ _=>Logic.I)(fun v w' k Hk _ _=>Hk))Call3 J3)as Pay3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in*end.
destruct(normal_bind_grades _ _ _ _ _ _ _ _ Body4 H4)as(vs4&pc4&ls4&rt4&val4&z4&u4&j4&h5&Args4&Look4&Call4&J4&Body5&H5& ->).
assert(Eb:FLOOKUP(locals st3)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord(n2w 2)]))by(unfold st3;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ea).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Eb in Args4;cbn in Args4;injection Args4 as<-.
assert(C3:code st3=Yi)by exact(proj1 M3).
unfold lookup_code in Look4;rewrite C3,YhlE in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of Call4 with evaluate(_,?st)=_=>set(c4:=st)in*end.
assert(Ar:Ya c4(strlit "arr")n1)by(unfold c4,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c4(strlit "i")(n2w 1))by(unfold c4,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c4 n1(n2w 1)p1 b1)by(split;[exact(eq_trans Mem3 Dp)|exact(eq_trans Mem8 Dn)]).
destruct(YhlD c4 z4 n1(n2w 1)p1 b1(w2n payload+w2n size)val4 M3 Ar Ix Dc S0 ltac:(lia)Call4)as(a&m& -> &Am&Em).
pose proof(YI _ _ _ _ Call4 M3)as M4.
pose proof(run_paid F _ _ _ _ _ c4 z4[ValWord n1;ValWord(n2w 1)]_ j4(fun v k=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\k<=1300+count_steps(w2n n)) (YlkV F)YhlE M3 eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hk=>ex_intro _ a(ex_intro _ n(conj eq_refl Hk))))Call4 J4)as(a5&m5&Eq&Pay4);injection Eq as<- <-.
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in*end.
assert(Sl:FLOOKUP(locals st4)(strlit "sl")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold st4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(goes_sound row_specs 60(row_specs_ok F)YlkL st4 _ _ 0 _ _ _ _ M4(one_name st4 _ _ Sl) (YEC _ st4) (YlkN a m _(fun _=>True)(fun _=>Logic.I))_ _ _ Body5 ltac:(discriminate)H5)as Out.
cbn[outcome]in Out;destruct Out as(? & ? &_&_&Q);rewrite N.add_0_l in Q.
pose proof(count_mono(w2n size)(hi-lo)ltac:(lia));pose proof(count_mono(w2n m)(hi-lo)ltac:(lia)).
pose proof(YlkY(w2n m)(hi-lo)ltac:(lia))as Sm.
clear -Le Pay2 Pay3 Pay4 Q Sm H H0.
unfold YlkZ;unfold YF in*;cbn[operand_steps List.fold_right]in*;lia.
Qed.
End Qdvl.
Module Qdvm.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7.
Import QJ Qe3 Qap QaO QhC QaR Qo8 Qc6 Qcg.
Import Classical.
Import QcL Qwz.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Rules.
Context {F:Type}.
Variables C Extra:N.
Definition spare(r:option(panSem.result 64)):N:=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>Extra end.
Definition YRE(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k+owed C r t<=b+spare r+C*room s/\(resumes r=true ->has_heap t).
  Definition spared(r:option(panSem.result 64)):N:=match r with Some(panSem.Return _)=>0|_=>Extra end.
Definition Ylkb(s:state 64 F)p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k+owed C r t<=b+spared r+C*room s/\(resumes r=true ->has_heap t).
Definition Ylkc root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->Ylkb s p b.
Lemma Ylkd s p b:YRE s p b ->Ylkb s p b.
Proof. intros P r t k E Nt W;destruct(P r t k E Nt W)as(A&Y);split;[assert(spare r<=spared r)by(destruct r as[[]|];cbn[spare spared];lia);lia|exact Y]. Qed.
Lemma call_split p b(s:state 64 F):floor_ok p=true ->mapped s ->has_heap s -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k<=b+spared r) ->Ylkb s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(YeC p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YeC p s t r Ok M H E R));nia|lia].
Qed.
  Lemma Ylke p b(s:state 64 F):floor_ok p=true ->mapped s ->has_heap s -> (forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k<=b+spare r) ->YRE s p b.
Proof.
intros Ok M H B r t k E Nt W;pose proof(B r t k E Nt W)as Le.
split;[|intro R;exact(proj2(YeC p s t r Ok M H E R))].
unfold owed;destruct(resumes r)eqn:R;[pose proof(proj1(YeC p s t r Ok M H E R));nia|lia].
Qed.
Lemma Y3O p a b(s:state 64 F):YRE s p a ->a<=b ->YRE s p b.
Proof. intros P L r t k E Nt W;destruct(P r t k E Nt W)as(A&Y);split;[lia|exact Y]. Qed.
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;cbn[spare];rewrite ?N.add_0_r;nia.
Theorem Ylkf D d g body price(I:state 64 F ->Prop):floor_ok body=true ->1<=d ->YF(While g body)+price<=D*d -> (forall s v,I s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->YRE(dec_clock s)body price) -> (forall s v r u,I s ->mapped s ->has_heap s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->evaluate(body,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+d<=room s/\I u) ->forall s,I s ->mapped s ->has_heap s ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While g body)s=Some k ->k+owed(C+D)r t<=2*YF(While g body)+price+spare r+(C+D)*room s/\(resumes r=true ->has_heap t).
Proof.
intros Fl Pos Rate Pay step s;remember(room s)as n eqn:Rn;revert s Rn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->Is M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
pose proof(step _ _ _ _ Is M H G Nz B)as next.
destruct(YaD YF body(dec_clock s))as[j J].
destruct(Pay s v Is M H G Nz _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
pose proof(YeC body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes spare spared];try(destruct(Low eq_refl)as(Low' &_));nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct(next ltac:(auto))as(smaller&Iu);destruct(YaD YF(While g body)u)as[h Hw];destruct(IH(room u)ltac:(lia)u eq_refl Iu(YI _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[|exact Y2];assert(D*(room u+d)<=D*room s)by(apply N.mul_le_mono_l;exact smaller);nia.
Qed.
  Section Quote.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable marks sites:prog 64 ->option N.
Fixpoint needs(p:prog 64):bool:=match marks p,sites p with None,None=>match p with|Seq a b|If _ a b=>needs a||needs b|Dec _ _ _ b=>needs b|While _ b=>true|DecCall _ _ f _ b=>match rate f with Some _=>true|None=>needs b end|panLang.Call _ f _=>match rate f with Some _=>true|None=>false end|_=>false end|_,_=>true end.
Definition Ylkg k sh f l q:option N:=match sites(DecCall k sh f l q)with Some n=>Some n|None=>YkUx prices rate k sh f l end.
Fixpoint once_quote fuel(p:prog 64):option N:=match fuel with O=>None|S fuel=>match marks p with Some n=>Some n|None=>if needs p then match p with|Seq a b=>plus(Some 1) (plus(once_quote fuel a) (once_quote fuel b)) |If _ a b=>match once_quote fuel a,once_quote fuel b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YF p)) (once_quote fuel b) |DecCall k sh f l b=>plus(Some(YF p)) (plus(Ylkg k sh f l b) (once_quote fuel b)) |panLang.Call(Some(_,None))f _=>if Yg2 p then plus(Some(YF p)) (YkUq prices rate f)else None|_=>None end else if floor_ok p then plain p else None end end.
Fixpoint site_list(p:prog 64):list(prog 64*N):=match marks p with Some _=>[]|None=>match sites p with Some n=>[(p,n)]|None=>[]end++match p with|Seq a b|If _ a b=>site_list a++site_list b|Dec _ _ _ b|DecCall _ _ _ _ b=>site_list b|_=>[]end end.
Definition YlYx root start(p:prog 64)n:=match p with DecCall k sh f l q=>forall s body ls rt,reached root start(DecCall k sh f l q)s ->mapped s ->has_heap s ->QJ.entry_call s f l body ls rt ->Ylkb(set_locals ls(dec_clock s))body n|_=>True end.
Variables(root:prog 64) (start:state 64 F).
Variable YNA:forall p n,plain p=Some n ->Yb0 root start p n.
Variable YIA:Yik root start prices.
Variable rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ylkc root start body n.
End Quote.
End Rules.
End Qdvm.
Module Qdvn.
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
Import QT Qap QQ QN Qbu QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7.
Import QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Import QcL Qwz Qdvm.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Here.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YRE F C Extra).
Lemma Ylkh key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma seq_here p q a b(s:state 64 F):once s p a ->(forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->once u q b) ->mapped s ->has_heap s ->once s(Seq p q) (1+(a+b)).
Proof.
intros P Q M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof P as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+spare Extra(Some z)+C*room s);lia|exact Y].
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes spare spared]in X.
destruct(Q u ltac:(first[exact L|reflexivity]) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+spare Extra r+C*room s);lia|exact Y2].
Qed.
Lemma Ylki key sh f args q a b(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylkb C Extra(set_locals ls(dec_clock s))body a) -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma Ylkj key sh f args q a b(s:state 64 F): (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->@Yb9 F YF body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros P Ok Q M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YeC _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yb9 F YF body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Here.
End Qdvn.
Module Qdvo.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi2 QdB Qad ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a QxW QaWP Qas QcFu QcFw Qap QaA QbY Qe3 QaR Qbu QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import Q52 QhP Qad Qc6 QcL QdW4 Qdqq Qdtr Qdvl Qdvm Qdvn QcFv Qmg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YJ9:N:=251658240.
Definition Yzd:N:=Eval vm_compute in record_step.
Definition list_flat:N:=Eval vm_compute in 1000+count_steps YJ9+540*YJ9.
Lemma Ylkk k(n len:word 64):w2n len<=YJ9 ->w2n n<=w2n len ->k<=1000+count_steps(w2n len)+540*w2n n ->k<=list_flat.
Proof.
intros Len Hn Hk;pose proof(count_mono(w2n len)YJ9 Len)as C;pose proof(N.le_trans _ _ _ Hn Len)as Nn.
assert(Eq:list_flat=1000+count_steps YJ9+540*YJ9)by(vm_compute;reflexivity);rewrite Eq.
generalize dependent(count_steps YJ9);generalize dependent YJ9;intros;lia.
Qed.
Section ListLoop.
Context {F:Type}.
Variables(row:prog 64) (width gain cheap dear rate:N).
Definition Ylkl:=While Yb96 row.
Definition Ylkm:=DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[Var Local(strlit "p");Var Local(strlit "len")] (DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YDT;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Ylkl YTM))).
Definition standing(hp fp sp arr cnt recs i:word 64)lo hi(s:state 64 F):Prop:=mapped s/\YaH s hp fp sp/\YbA hp fp sp/\Ya s(strlit "recs")recs/\Ya s(strlit "i")i/\ FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) /\Ysv s arr(w2n cnt)lo hi/\ hi<=w2n arr/\w2n arr+w2n cnt*16<=w2n recs/\w2n recs+w2n cnt*width<=w2n hp.
Hypothesis Short:width<=120.
Hypothesis Gain:1<=gain.
Hypothesis Ordinary:ordinary_or_raise row=true.
Hypothesis Alloc_floor:floor_ok(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YDT;panLang.Const(n2w width)]]panLang.Skip)=true.
Hypothesis Floor:floor_ok row=true.
Hypothesis Keeps_recs:QaO.framed(strlit "recs")row=true.
Hypothesis Keeps_lst:QaO.framed(strlit "lst")row=true.
Hypothesis Stride:nested_stride(strlit "i")row=Some 1.
Hypothesis Row_cost:forall hp fp sp arr cnt recs i lo hi s t k,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->hi-lo<=YJ9 ->evaluate(row,s)=(None,t) ->source_work YF row s=Some k ->k<=cheap.
Hypothesis Row_keeps:forall hp fp sp arr cnt recs i lo hi s t,standing hp fp sp arr cnt recs i lo hi s ->w2n i<w2n cnt ->evaluate(row,s)=(None,t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\(forall a,w2n a+8<=w2n recs ->memory t a=memory s a).
Hypothesis Row_dear:@Yb9 F YF row dear.
Hypothesis Dear:dear<=cheap+Yzd.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(row,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+gain<=room s.
Hypothesis Rate:YF Ylkl+cheap<=rate*gain.
Lemma Ylkn(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s Yb96=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold Yb96,YDT in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Definition stand lo hi(s:state 64 F):=exists hp fp sp arr cnt recs i,standing hp fp sp arr cnt recs i lo hi s.
Theorem loop_paid lo hi s:hi-lo<=YJ9 ->stand lo hi s ->has_heap s ->YRE rate Yzd s Ylkl(2*YF Ylkl+cheap).
Proof.
intros Len St H.
refine(Ylkf 0 Yzd rate gain Yb96 row cheap(stand lo hi)Floor Gain Rate _ _ s St _ H).
- intros u v(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz.
destruct St' as(M' &P&O&R&I&L&D&Rest).
pose proof(Ylkn u i arr cnt v I L G Nz)as Lt.
apply Ylke;[exact Floor|exact M|exact Hu|];intros r t k E Nt W0.
pose proof(YuF row Ordinary _ _ _ E)as Exit.
destruct r as[o|];[|cbn[spare];pose proof(Row_cost hp fp sp arr cnt recs i lo hi(dec_clock u)t k(conj M'(conj P(conj O(conj R(conj I(conj L(conj D Rest)))))))Lt Len E W0);lia].
pose proof(Row_dear(dec_clock u)_ _ _ M E Nt W0);destruct o;cbn[QfC.YaBc]in Exit;try contradiction;cbn[spare];lia.
- intros u v r z(hp&fp&sp&arr&cnt&recs&i&St')M Hu G Nz E Res.
split;[exact(Shrinks(dec_clock u)r z M Hu E Res)|].
destruct St' as(M' &P&O&R&I&L&D&B0&B1&B2).
pose proof(Ylkn u i arr cnt v I L G Nz)as Lt.
pose proof(YuF row Ordinary _ _ _ E)as Exit.
destruct Res as[->| ->];[|destruct Exit].
assert(Sd:standing hp fp sp arr cnt recs i lo hi(dec_clock u))by exact(conj M'(conj P(conj O(conj R(conj I(conj L(conj D(conj B0(conj B1 B2))))))))).
destruct(Row_keeps hp fp sp arr cnt recs i lo hi(dec_clock u)z Sd Lt E)as(next&Pz&Oz&Grow&Mem).
exists next,fp,sp,arr,cnt,recs,(i+n2w 1)%w.
pose proof(w2n_lt hp)as Fit.
split;[exact(YI _(dec_clock u)_ _ E M)|split;[exact Pz|split;[exact Oz|split;[|split;[|split;[|split;[|split;[exact B0|split;[exact B1|lia]]]]]]]]].
+unfold Ya;rewrite(QaO.Ybf _ row Keeps_recs _ _ _ E Logic.I);exact R.
+pose proof(YhZ(strlit "i")row 1 Stride(dec_clock u)i I)as Next;rewrite E in Next;exact Next.
+rewrite(QaO.Ybf _ row Keeps_lst _ _ _ E Logic.I);exact L.
+apply(descriptors_frame(dec_clock u)z arr(w2n cnt)lo hi D ltac:(lia));intros a A B;apply Mem;lia.
- destruct St as(? & ? & ? & ? & ? & ? & ? & (M&_));exact M.
Qed.
Definition Ylko:N:=YF Ylkm+(list_flat+(20+(84+(20+(1+((2*YF Ylkl+cheap)+YF YTM)))))).
Lemma Ylkp(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YJ9 ->Ylkb rate Yzd s(Yh guestFn_rlp_list_to_slices)list_flat.
Proof.
intros M H P L Ls Len;apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
pose proof(slices_price F _ _ _ _ M E Nt W0)as Any.
assert(Dr:slices_cost<=Yzd)by(vm_compute;discriminate).
destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _ s t[ValWord p;ValWord len]_ k(fun _ k=>k<=list_flat)(YlkK F)slices_lookup M Ls eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hn Hk=>Ylkk k n len Len Hn Hk))E W0)as Q;cbv beta in Q;lia.
Qed.
Lemma Ylkq:forall ps body rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(body,rt)) ->@Yb9 F YF body 84.
Proof. intros ps body rt D;refine(YamU _ _ _ _ _ D _);vm_compute;reflexivity. Qed.
Lemma Ylkr(s:state 64 F):mapped s ->has_heap s ->YRE rate Yzd s YTM(YF YTM).
Proof.
intros M H;apply Ylke;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YTM in*;rewrite YaW in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Theorem Ylks hp fp sp p len(s:state 64 F):mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YJ9 ->has_heap s ->YRE rate Yzd s Ylkm Ylko.
Proof.
intros M P0 O0 Ps Ls Lim Len H.
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[Var Local(strlit "p");Var Local(strlit "len")]=Some vs ->vs=[ValWord p;ValWord len]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-;reflexivity. }
refine(Y3O _ _ _ _ _ _(Ylki rate Yzd(strlit "lst")_ _ _ _ list_flat(20+(84+(20+(1+((2*YF Ylkl+cheap)+YF YTM)))))s _ _ M H)_);[| |unfold Ylko,Ylkm;apply N.le_refl].
- intros vs pc ls rt A L;rewrite(Arg vs A)in L.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch goal with|-Ylkb _ _ ?st _ _=>refine(Ylkp st p len M H _ _ eq_refl Len)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs pc ls rt sl mid A L Call Mm Hm;rewrite(Arg vs A)in L;clear vs A Arg.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")p)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycls c0 mid hp fp sp p len sl M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBD c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord&_).
injection Sl as<-.
lazymatch goal with|-YRE _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YDT=Some(ValWord n))by(unfold bound,YDT;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Arg:forall vs,extra.OPT_MMAP(eval bound)[Panop Mul[YDT;panLang.Const(n2w width)]]=Some vs ->vs=[ValWord(n*n2w width)%w]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Cnt in A;injection A as<-;reflexivity. }
refine(Y3O _ _ _ _ _ _(Ylkj rate Yzd(strlit "recs")_ _ _ _ 84(20+(1+((2*YF Ylkl+cheap)+YF YTM)))bound _ _ _ Mm Hm)_); [| | |assert(YF(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YDT;panLang.Const(n2w width)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Ylkl YTM)))<=20)by(unfold YDT,YF;cbn[operand_steps List.fold_right];lia);lia].
+exact Ylkq.
+exact Alloc_floor.
+intros vs pc ls rt rv z A L Alloc Mz Hz;rewrite(Arg vs A)in L;rewrite C in L.
set(q:=Yac hp(n2w(w2n n*16)))in*.
destruct(YAp _ _ _ _(dec_clock bound)z q fp sp rv C At Ord L Alloc)as(-> &Room&Ptr&Ok&AllocMem).
lazymatch goal with|-YRE _ _ ?st _ _=>set(st1:=st)in*end.
refine(Y3O _ _ _ _ _ _(Ylkh rate Yzd _ _ _ _(1+((2*YF Ylkl+cheap)+YF YTM))st1 _ Mz Hz)_); [|assert(Sd:YF(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Ylkl YTM))<=20)by(unfold YF;cbn[operand_steps];lia);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YRE _ _ ?st _ _=>set(entry:=st)in*end.
assert(Size:w2n(n*n2w width)%w=w2n n*width).
{ change(w2n n<=1944059872)in Bnd;assert(Wd:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold word_mul;rewrite Wd,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;nia. }
rewrite Size in Room.
refine(seq_here rate Yzd Ylkl YTM _ _ entry _ _ Mz Hz).
*refine(loop_paid(w2n p)(w2n p+w2n len)entry ltac:(lia)_ Hz).
exists(Yac q(n*n2w width)%w),fp,sp,hp,n,q,(n2w 0).
split;[exact Mz|split;[exact Ptr|split;[exact Ok|split;[|split;[|split;[|split;[|split;[exact Lim|split;[exact Start|exact Room]]]]]]]]].
-- unfold entry,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
-- unfold Ysv,descriptor in*;change(memory entry)with(memory z);rewrite AllocMem;exact D0.
*intros u _ Mu Hu;exact(Ylkr u Mu Hu).
Qed.
End ListLoop.
End Qdvo.
Module Qdvp.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp Qdtq QdrQ Q7U Qdvj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition Ylkt n:N:=6000+count_steps n+(540+key_step)*n.
Definition blob_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>(forall k,kx k) /\ forall v w' k,k<=Ylkt(w2n n) ->kr v w' k|_=>False end.
Definition Ylku(E:env)n c a0(l:env)(_:world)(a:N):Prop:=exists j:word 64,w2n j<=w2n(n:word 64) /\l=upd(strlit "i")(ValWord j)E/\a<=a0+c*w2n j.
Theorem Ylkv F:@spec_ok F(strlit "decode_blob_hashes")blob_spec.
Proof.
apply(body_ok F row_specs 60 _ _ _ _ _(row_specs_ok F)hashes_decl eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[a0]|?|? ?][|[[n]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_decode_blob_hashes,row_specs;cbn[Yh body].
freed Hx.
match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(strlit "lst",panSem.RStruct[_;panSem.Val(Word ?m)])]=>assert(Few:w2n m<=w2n n)by assumption;assert(Start:a<=2000+count_steps(w2n n)+540*w2n m)by(unfold after in*;lia);revert Start;generalize a;intros a1 Start;apply(Ye0(Ylku E m key_step a1));[exists(n2w 0);split;[change(w2n(n2w 0:word 64))with 0;lia|split;[reflexivity|lia]]|]end end.
intros l u b(j&Lj& -> &Pay);match type of Lj with _<=w2n ?x=>rename x into m end;reduce;split;[apply Hx|split;intro G].
all:freed Hx.
1:{ tests;assert(E:w2n(j+n2w 1)%w=w2n j+1)by(apply YXE;pose proof(Ykd m);lia).
exists(j+n2w 1)%w;split;[rewrite E;lia|split;[reflexivity|rewrite E;unfold after,key_step in*;lia]]. }
all:apply Hr;unfold after,Ylkt,key_step in*;clear -Few Pay Start Lj;nia.
Qed.
End Qdvp.
Module Qdvq.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB QoU QdIn QdZV QdZq QdZs Qdqq Qdtp Qdtq QdrQ Q7U Qdvj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma Ylkw:Yj1(strlit "tx_to_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_to_item)One.
Proof. look_up. Qed.
Lemma Ylkx:Yj1(strlit "tx_bytes_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_bytes_item) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Theorem Ylky F:@spec_ok F(strlit "tx_to_item") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)Ylkw eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_to_item,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem Ylkz F:@spec_ok F(strlit "tx_bytes_item") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)Ylkx eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_bytes_item,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Lemma Yll0 F:@Yb9 F YF(Yh guestFn_tx_list_item)field_cost.
Proof.
refine(YqD F item_specs 60 _(List.map strlit["arr";"i"])_(item_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
assert(Hr:forall v w' k,k<=field_cost ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
all:iwalk;unfold after,field_cost in*;first[apply Hx;lia|apply Hr;lia].
Qed.
Definition Yll1:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_fail",fails 10)].
Lemma Yll2 F:@specs_ok F Yll1.
Proof. apply specs_cons;[apply item_split_ok|apply specs_cons;[exact(fail_ok F)|apply specs_nil]]. Qed.
Lemma Yll3 F:@Yb9 F YF(Yh guestFn_rlp_decode_fully)field_cost.
Proof.
refine(YqD F Yll1 60 _(List.map strlit["p";"len"])_(Yll2 F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
assert(Hr:forall v w' k,k<=field_cost ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_rlp_decode_fully,Yll1;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold fails];unfold after,field_cost in*;first[apply Hx;lia|apply Hr;lia].
Qed.
End Qdvq.
Module Qdvr.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7.
Import QaS QJ Qe3 Qap QaO QhC QaR Qo8 Qag Qc6 Qcg.
Import Classical.
Import QcL Qwz.
Import Qdvm Qdvn QaN.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Section Walk.
Context {F:Type}.
Variables C Extra:N.
Local Abbreviation once:=(@YRE F C Extra).
Local Ltac settle c z:=lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+c*room z<=rhs)end;cbn[spare];rewrite ?N.add_0_r;nia.
Lemma Yll4 key sh e q n(s:state 64 F):(forall v,eval s e=Some v ->sh=shape_of v ->once(set_var key v s)q n) ->mapped s ->has_heap s ->once s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl Shp o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+spare Extra o+C*room s);lia|exact G].
Qed.
Lemma Yll5 key sh f args q a b(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylkb C Extra(set_locals ls(dec_clock s))body a) -> (forall vs body ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=sh ->shape_of v=rt ->clock s<>0 ->mapped z ->has_heap z ->once(set_var key v(set_locals(locals s)z))q b) ->mapped s ->has_heap s ->once s(DecCall key sh f args q) (YF(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(YaD YF q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact B|reflexivity])ltac:(congruence)ltac:(congruence)Z Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma Yll6 kind f args a(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylkb C Extra(set_locals ls(dec_clock s))body a) ->Yg2(panLang.Call kind f args)=true ->(forall dst h,kind<>Some(dst,Some h)) ->mapped s ->has_heap s ->once s(panLang.Call kind f args) (YF(panLang.Call kind f args)+a).
Proof.
intros P Pure Hd M H r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P vs body ls rt ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity]))as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- assert(W0:Some(YF(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as<-;clear W.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]|].
destruct kind as[[[[kd key]|]h]|];try solve[injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);destruct kd.
+split;[settle C z|intros _;exists low;exact Al].
+assert(Ne:key<>strlit "heap_ptr").
{ unfold Yg2 in Pure;cbn[keeps_key]in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn[Yayy]in D;apply bool_decide_spec in D;congruence. }
destruct(YkUl low z Al)as(hp&Hp&Rz).
lazymatch goal with|-context[owed C _ ?u]=>assert(Au:YaK(w2n hp)(globals u))by(destruct Hp as(h0&H0&B0);exists h0;split;[change(FLOOKUP(globals z|+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);pose proof(YkUm _ u Au)as Ru end.
split;[cbn[owed resumes spare spared];nia|intros _;eexists;exact Au].
- destruct kind as[[dst[[label[binding handler]]|]]|];cbn beta iota in W,E;[exact(False_ind _(Hd _ _ eq_refl))| |].
all:injection W as<-;injection E as<- <-;split;[settle C z|intros _;exact(Y eq_refl)].
Qed.
Lemma Yll7 e p q a b(s:state 64 F):(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->once s p a) ->(eval s e=Some(ValWord(n2w 0)) ->once s q b) ->once s(If e p q) (YF(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
rewrite<-?YaW in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in*.
- destruct(YaD YF q s)as[j J];rewrite J in W;injection W as<-.
destruct(Q ltac:(apply bool_decide_spec in Z;subst w;first[exact G|reflexivity])_ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
- destruct(YaD YF p s)as[j J];rewrite J in W;injection W as<-.
destruct(P w ltac:(first[exact G|reflexivity])ltac:(intro Zw;rewrite(proj2(bool_decide_spec _)Zw)in Z;discriminate Z)_ _ _ E Nt J)as(X&Y);split;[lia|exact Y].
Qed.
Definition leaf(p:prog 64):bool:=match p with panLang.Skip|panLang.Assign _ _ _|panLang.Store _ _|panLang.Raise _ _|panLang.Return _=>true|_=>false end.
Lemma leaf_here p(s:state 64 F):leaf p=true ->floor_ok p=true ->mapped s ->has_heap s ->once s p(YF p).
Proof.
intros L Ok M H;apply Ylke;[exact Ok|exact M|exact H|];intros r t k E Nt W.
rewrite YaW in W;destruct p;try discriminate L;cbn[work_layer]in W;injection W as<-;lia.
Qed.
Definition entry_env(T:mlstring ->option N):=forall f n,T f=Some n ->forall(s:state 64 F)vs body ls rt,mapped s ->has_heap s ->lookup_code Yi f vs=Some(body,(ls,rt)) ->Ylkb C Extra(set_locals ls(dec_clock s))body n.
Variable T:mlstring ->option N.
Variable Env:entry_env T.
Fixpoint walk(p:prog 64):option N:=match p with|Dec _ _ _ q=>match walk q with Some n=>Some(YF p+n)|None=>None end|Seq a b=>match walk a,walk b with Some x,Some y=>Some(1+(x+y))|_,_=>None end|If _ a b=>match walk a,walk b with Some x,Some y=>Some(YF p+N.max x y)|_,_=>None end|DecCall _ _ f _ q=>match T f,walk q with Some x,Some y=>Some(YF p+(x+y))|_,_=>None end|panLang.Call(Some(_,None))f _=>if Yg2 p then match T f with Some x=>Some(YF p+x)|None=>None end else None|_=>if leaf p&&floor_ok p then Some(YF p)else None end.
Theorem walk_ok p:forall n(s:state 64 F),walk p=Some n ->mapped s ->has_heap s ->once s p n.
Proof.
induction p;intros n0 st Q M H;cbn[walk]in Q;try solve[destruct(_&&_)%bool eqn:B in Q;[|discriminate Q];apply andb_true_iff in B as(B1&B2);injection Q as<-;exact(leaf_here _ st B1 B2 M H)].
- destruct(walk p)as[x|]eqn:W;[|discriminate Q];injection Q as<-;apply Ylkh;[|exact M|exact H];intros v _;exact(IHp x(set_var _ v st)eq_refl M H).
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(walk p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply seq_here;[exact(IHp1 x st eq_refl M H)|intros u _ Mu Hu;exact(IHp2 y u eq_refl Mu Hu)|exact M|exact H].
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(walk p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply Yll7;[intros w _ _;exact(IHp1 x st eq_refl M H)|intros _;exact(IHp2 y st eq_refl M H)].
- destruct o as[[dst[h|]]|];try discriminate Q.
destruct(Yg2 _)eqn:Wr;[|discriminate Q];destruct(T m)as[x|]eqn:Tm;[|discriminate Q];injection Q as<-.
apply Yll6;[|exact Wr|intros d h Bad;discriminate Bad|exact M|exact H].
intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
- destruct(T m0)as[x|]eqn:Tm;[|discriminate Q];destruct(walk p)as[y|]eqn:W;[|discriminate Q];injection Q as<-.
apply Ylki;[|intros vs body ls rt v z _ _ _ Mz Hz;apply(IHp y);[reflexivity|exact Mz|exact Hz]|exact M|exact H].
intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
Qed.
Variable mk:prog 64 ->bool.
Fixpoint spine(n:N)(p:prog 64):option N:=if mk p then Some n else match p with|Dec _ _ _ q=>match spine n q with Some x=>Some(YF p+x)|None=>None end|Seq a b=>match walk a,spine n b with Some x,Some y=>Some(1+(x+y))|_,_=>None end|DecCall _ _ f _ q=>match T f,spine n q with Some x,Some y=>Some(YF p+(x+y))|_,_=>None end|_=>None end.
Theorem spine_ok n p:forall m(s:state 64 F),spine n p=Some m ->mapped s ->has_heap s -> (forall target u,caller_path mk target u p s ->mapped u ->has_heap u ->once u target n) ->once s p m.
Proof.
induction p;intros total st Q M H At;cbn[spine]in Q;match type of Q with context[mk ?q]=>destruct(mk q)eqn:Mk;[injection Q as<-;exact(At _ st(at_mark _ _ _ Mk)M H)|]end;try discriminate Q.
- destruct(spine n p)as[x|]eqn:W;[|discriminate Q];injection Q as<-;apply Yll4;[|exact M|exact H];intros v V Sh.
apply(IHp x);[reflexivity|exact M|exact H|];intros tg u Path Mu Hu;exact(At tg u(after_dec _ _ _ _ _ _ _ _ _ Mk V Sh Path)Mu Hu).
- destruct(walk p1)as[x|]eqn:W1;[|discriminate Q];destruct(spine n p2)as[y|]eqn:W2;[|discriminate Q];injection Q as<-.
apply seq_here;[exact(walk_ok p1 x st W1 M H)| |exact M|exact H];intros z E Mz Hz.
refine(IHp2 y z eq_refl Mz Hz _);intros tg u Path Mu Hu;exact(At tg u(after_seq _ _ _ _ _ _ _ Mk E Path)Mu Hu).
- destruct(T m0)as[x|]eqn:Tm;[|discriminate Q];destruct(spine n p)as[y|]eqn:W;[|discriminate Q];injection Q as<-.
apply Yll5;[| |exact M|exact H].
+intros vs body ls rt _ L;rewrite(proj1 M)in L;exact(Env _ _ Tm st vs body ls rt M H L).
+intros vs body ls rt v z A L E S1 S2 Ck Mz Hz;apply(IHp y);[reflexivity|exact Mz|exact Hz|];intros tg u Path Mu Hu.
exact(At tg u(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mk(ex_intro _ vs(conj A(conj L Ck)))E S1 S2 Path)Mu Hu).
Qed.
End Walk.
End Qdvr.
Module Qdvs.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a QxW QcFw Qap QaA QbY Qe3 QaR Qbu QdW QhL QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import QcL QdW4 Qdqq Qdtr Qdvl Qdvm.
Import Qdvo Qdvp Qdvq Qdvr QcFw Qa0b QDW Qdtp Qmg.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Called.
Context {F:Type}.
Variable C:N.
Local Abbreviation called:=(@Ylkb F C Yzd).
Lemma field_low:field_cost<=Yzd.
Proof. vm_compute;discriminate. Qed.
Lemma entry_facts f ps body sh vs b ls rt:FLOOKUP Yi f=Some(ps,(body,sh)) ->lookup_code Yi f vs=Some(b,(ls,rt)) ->b=body/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\List.map snd ps=List.map(shape_of(a:=64))vs.
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B;split;[reflexivity|split;[reflexivity|]].
clear -B;induction B as[|x y l m H _ IH];[reflexivity|cbn[List.map];f_equal;[exact H|exact IH]].
Qed.
Lemma Yll8 f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->@Yb9 F YF body n ->floor_ok body=true ->forall(s:state 64 F)vs b ls rt,mapped s ->has_heap s ->lookup_code Yi f vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b n.
Proof.
intros D Fine Fl s vs b ls rt M H L;destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> & -> &_).
apply call_split;[exact Fl|exact M|exact H|];intros r t k E Nt W0;lazymatch type of E with evaluate(_,?st)=_=>pose proof(Fine st r t k M E Nt W0)as Any end;lia.
Qed.
Lemma Yll9 f ps body sh cheap:FLOOKUP Yi f=Some(ps,(body,sh)) ->@spec_ok F f(field field_cost cheap(fun _=>True)) ->floor_ok body=true ->cheap<=field_cost ->forall(s:state 64 F)vs b ls rt,mapped s ->has_heap s ->lookup_code Yi f vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b cheap.
Proof.
intros D Ok Fl Le s vs b ls rt M H L;destruct(entry_facts _ _ _ _ _ _ _ _ D L)as(-> & -> &Sh).
apply call_split;[exact Fl|exact M|exact H|];intros r t k E Nt W0;pose proof field_low as Low.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(Ok _ _ _ D st _ vs(fun k=>k<=field_cost)(fun _ _ k=>k<=cheap)M(YEC _ st)eq_refl Sh(conj(fun k Hk=>Hk)(fun v w' k Hk _ _=>Hk))_ _ _ E Nt W0)as Q end.
destruct r as[[]|];cbn[spared];cbv beta iota in Q;try lia;destruct Q as(? &_&Q);lia.
Qed.
Definition clear_cost:N:=2590459777786.
Definition YllA:list(mlstring*N):=[(strlit "memzero",clear_cost);(strlit "tx_scalar_word",5000);(strlit "tx_scalar_u256",12000);(strlit "tx_fixed_bytes",2000); (strlit "tx_to_item",2000);(strlit "tx_bytes_item",2000)].
Definition fields(f:mlstring):option N:=match List.find(fun x=>bool_decide(fst x=f))YllA with Some x=>Some(snd x)|None=>None end.
Local Transparent Yi guestAst.
Lemma clear_decl:exists ps body sh,FLOOKUP Yi(strlit "memzero")=Some(ps,(body,sh)) /\floor_ok body=true.
Proof. do 3 eexists;split;vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YllB:@entry_env F C Yzd fields.
Proof.
intros f n Q s vs b ls rt M H L;unfold fields,YllA in Q;cbn[List.find fst snd]in Q.
repeat match type of Q with context[bool_decide(?x=f)]=>destruct(bool_decide(x=f))eqn:Eq;[apply bool_decide_spec in Eq;subst f;injection Q as<-|clear Eq]end;[..|discriminate Q].
- destruct clear_decl as(ps&body&sh&D&Fl);refine(Yll8 _ _ _ _ _ D _ Fl s vs b ls rt M H L);refine(YamU _ _ _ _ _ D _);vm_compute;reflexivity.
- refine(Yll9 _ _ _ _ _ scalar_word_decl(scalar_word_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yll9 _ _ _ _ _ scalar_wide_decl(scalar_wide_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yll9 _ _ _ _ _ fixed_item_decl(fixed_item_ok F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yll9 _ _ _ _ _ Ylkw(Ylky F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
- refine(Yll9 _ _ _ _ _ Ylkx(Ylkz F)_ _ s vs b ls rt M H L);vm_compute;[reflexivity|discriminate].
Qed.
  Definition YllC:N:=Eval vm_compute in 1300+count_steps YJ9.
Definition YllD:N:=Eval vm_compute in Ylkt YJ9.
Definition YllE(v:panSem.v 64)(k:N):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>k<=1300+count_steps(w2n n)|_=>True end.
Definition YllF(v:panSem.v 64)(k:N):Prop:=match v with panSem.RStruct[panSem.Val(Word f);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _)]=>k<=1100+Yle4 f n|_=>True end.
Lemma YllG(s:state 64 F)arr idx p n lo hi vs b ls rt:mapped s ->has_heap s ->vs=[ValWord arr;ValWord idx] ->descriptor s arr idx p n ->lo<=w2n p ->w2n p+w2n n<=hi ->hi<dimword 64 ->hi-lo<=YJ9 ->lookup_code Yi(strlit "tx_list_item")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b YllC.
Proof.
intros M H ->Ds Lo Hi Top Len L;destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(-> & -> &Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(Yll0 F st r t k M E Nt W0)as Any end;pose proof field_low as Low;destruct r as[[]|];cbn[spared];try lia.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(I:Ya entry(strlit "i")idx)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhlD entry t arr idx p n hi v M A I Ds Hi Top E)as(a&m& -> &P1&P2).
pose proof(run_paid F _ _ _ _ _ entry t[ValWord arr;ValWord idx]_ k YllE(YlkV F)list_item_decl M eq_refl eq_refl(fun w=>conj(fun _=>Logic.I)(fun a n w' k Hk=>Hk))E W0)as Q;cbn[YllE ValWord]in Q.
pose proof(count_mono(w2n m)YJ9 ltac:(lia))as Mo;assert(Eq:YllC=1300+count_steps YJ9)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma YllH(s:state 64 F)p n vs b ls rt:mapped s ->has_heap s ->vs=[ValWord p;ValWord n] ->w2n p+w2n n<dimword 64 ->w2n n<=YJ9 ->lookup_code Yi(strlit "rlp_decode_fully")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b YllC.
Proof.
intros M H ->Top Len L;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ YleA L)as(-> &Els&Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(Yll3 F st r t k M E Nt W0)as Any end;pose proof field_low as Low;destruct r as[[]|];cbn[spared];try lia.
pose proof(YaAt p n _ _ _(dec_clock s)t v M L0 E)as Full.
destruct(YaAu _ _ _ Full Top)as(flag&a&m& -> &P1&P2).
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k YllF(YleC F)YleA M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun f a n t w' k Hk=>Hk))E W0)as Q;cbn[YllF ValWord]in Q.
pose proof(YlkS flag m);pose proof(count_mono(w2n m)YJ9 ltac:(lia))as Mo;assert(Eq:YllC=1300+count_steps YJ9)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
Lemma YllI(s:state 64 F)p n vs b ls rt:mapped s ->has_heap s ->vs=[ValWord p;ValWord n] ->w2n n<=YJ9 ->lookup_code Yi(strlit "decode_blob_hashes")vs=Some(b,(ls,rt)) ->called(set_locals ls(dec_clock s))b YllD.
Proof.
intros M H ->Len L;destruct(entry_facts _ _ _ _ _ _ _ _ hashes_decl L)as(-> &Els&Sh).
apply call_split;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
lazymatch type of E with evaluate(_,?st)=_=>pose proof(hashes_work F st r t k M E Nt W0)as Any end;assert(Low:hashes_price<=Yzd)by(vm_compute;discriminate);destruct r as[[]|];cbn[spared];try lia.
pose proof(run_paid F _ _ _ _ _(set_locals ls(dec_clock s))t[ValWord p;ValWord n]_ k(fun _ k=>k<=Ylkt(w2n n))(Ylkv F)hashes_decl M Els eq_refl(fun w=>conj(fun _=>Logic.I)(fun v w' k Hk=>Hk))E W0)as Q;cbv beta in Q.
assert(Mo:Ylkt(w2n n)<=Ylkt YJ9)by(pose proof(count_mono(w2n n)YJ9 Len);unfold Ylkt;generalize dependent(count_steps YJ9);generalize dependent YJ9;intros;nia).
assert(Eq:YllD=Ylkt YJ9)by(vm_compute;reflexivity);rewrite Eq;lia.
Qed.
End Called.
End Qdvs.
Module Qdvt.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qi2 QYB ProtectedGlobal.
Import Q7U QWH Qa6 QnP.
Import Qa0a Qas Qap QaA QbY Qe3 QaR QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import QcL QdW4 Qdqq Qdtr Qdvl Qdvm Qa7Z Qdvo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YllJ:N:=Eval vm_compute in YlkZ YJ9.
Definition YllK:N:=Eval vm_compute in 200+YlkW YJ9.
Definition YD8:N:=Eval vm_compute in(YF(While Yb96 YGX)+YllJ)/32+1.
Definition YllL:N:=Eval vm_compute in Ylko YGX 24 YllJ.
Definition YllM:N:=Eval vm_compute in Ylko auth_row 120 YllK.
Lemma YllN a b:a<=b ->YlkZ a<=YlkZ b.
Proof. intro H;pose proof(count_mono a b H);pose proof(YlkY a b H);unfold YlkZ;lia. Qed.
Lemma YllO a b:a<=b ->YlkW a<=YlkW b.
Proof. intro H;pose proof(count_mono a b H);unfold YlkW;lia. Qed.
Section Lists.
Context {F:Type}.
Theorem YllP hp fp sp p len(s:state 64 F):mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YJ9 ->has_heap s ->YRE YD8 Yzd s(Yh guestFn_decode_access_list)YllL.
Proof.
change(Yh guestFn_decode_access_list)with(Ylkm YGX 24).
refine(Ylks YGX 24 32 YllJ record_step YD8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(Ylka u t hp0 fp0 sp0 i arr cnt lo hi k M P O I L D Lt ltac:(lia)E W0)_).
exact(YllN _ _ Small).
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
destruct(YbBY u t hp0 fp0 sp0 M P O E)as(next&Pn&On&Grow).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;refine(YbBS u t hp0 fp0 sp0 recs i a M P O R I _ ltac:(lia)E).
intros off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(w2n_lt hp0);pose proof(YbBa recs i off ltac:(lia)Sm)as B;rewrite<-Eq in B;lia.
- exact(record_work F).
- intros u r z M H E Res;exact(Yl9i F u r z M H E Res).
Qed.
Theorem YllQ hp fp sp p len(s:state 64 F):mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YJ9 ->has_heap s ->YRE YD8 Yzd s(Yh guestFn_decode_authorizations)YllM.
Proof.
change(Yh guestFn_decode_authorizations)with(Ylkm auth_row 120).
refine(Ylks auth_row 120 96 YllK grant_step YD8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(YlkX u t hp0 fp0 sp0 i arr cnt lo hi _ _ _ k M P O I L D Lt ltac:(lia)E W0)_).
pose proof(YllO _ _ Small)as Le.
assert(Eq:YllK=200+YlkW YJ9)by(vm_compute;reflexivity);rewrite Eq.
lazymatch goal with|-100+?x+_<=_=>assert(x<=20)by(vm_compute;discriminate)end;lia.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
assert(Fit:w2n recs+120*w2n cnt<=dimword 64)by(pose proof(w2n_lt hp0);lia).
destruct(YbCQ u t recs i(w2n cnt)arr M R I Lt Fit ltac:(lia)E hp0 fp0 sp0 P O ltac:(lia))as(next&Pn&On&Grow&_).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;destruct(YbCQ u t recs i(w2n cnt)a M R I Lt Fit Low E hp0 fp0 sp0 P O ltac:(lia))as(_&_&_&_&Same);exact Same.
- exact(grant_work F).
- intros u r z M H E Res;exact(Yl9j F u r z M H E Res).
Qed.
End Lists.
End Qdvt.
Module Qdvu.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import QdB ProtectedGlobal.
Import Q7U QWH Qa6 QnP Q7E.
Import Qa0a QxW Qas QcFw Qap QaA QbY Qe3 QaR QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import QcL QdW4 Qdqq Qdtr Qdvm Qdvn QcFv.
Import Qdvo Qdvr QcFw QDW Qdtp Qdvs Qdvt Qb3e Qro Q9j Q1s QZ9 Q7E QaP Q9z QcFz.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma YllR(v:panSem.v 64):One=shape_of v ->exists w,v=ValWord w.
Proof. destruct v as[[w]|vs|? ?];intro H;[exists w;reflexivity|discriminate H|discriminate H]. Qed.
Section Arms.
Context {F:Type}.
Local Abbreviation once:=(@YRE F YD8 Yzd).
Definition fielded(tx arr cnt:word 64)lo hi(hp fp sp:word 64)(s:state 64 F):Prop:=YaH s hp fp sp/\YbA hp fp sp/\Ya s(strlit "tx")tx/\Ya s(strlit "arr")arr/\Ysv s arr(w2n cnt)lo hi/\ w2n tx+400<=w2n arr/\w2n arr+w2n cnt*16<=w2n hp/\hi<=w2n hp/\hi-lo<=YJ9.
Definition YllS k1 k2 g idx tail:prog 64:=DecCall k1(Comb[One;One])(strlit "tx_list_item")[Var Local(strlit "arr");idx] (DecCall k2(Comb[One;One])g[RField 0(Var Local k1);RField 1(Var Local k1)]tail).
Definition YllT g n:=forall(z:state 64 F)p len hp fp sp vs b ls rt,mapped z ->has_heap z ->YaH z hp fp sp ->YbA hp fp sp ->w2n p+w2n len<=w2n hp ->w2n len<=YJ9 ->vs=[ValWord p;ValWord len] ->lookup_code Yi g vs=Some(b,(ls,rt)) ->Ylkb YD8 Yzd(set_locals ls(dec_clock z))b n.
Lemma YllU:YllT(strlit "decode_access_list")YllL.
Proof.
intros z p len hp fp sp vs b ls rt M H P O Lim Len ->L;destruct(entry_facts _ _ _ _ _ _ _ _ access_decl L)as(-> & -> &_).
apply Ylkd;lazymatch goal with|-YRE _ _ ?st _ _=>refine(YllP hp fp sp p len st M P O _ _ Lim Len H)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YllV:YllT(strlit "decode_authorizations")YllM.
Proof.
intros z p len hp fp sp vs b ls rt M H P O Lim Len ->L;destruct(entry_facts _ _ _ _ _ _ _ _ authorizations_decl L)as(-> & -> &_).
apply Ylkd;lazymatch goal with|-YRE _ _ ?st _ _=>refine(YllQ hp fp sp p len st M P O _ _ Lim Len H)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YllW:YllT(strlit "decode_blob_hashes")YllD.
Proof. intros z p len hp fp sp vs b ls rt M H _ _ _ Len Eq L;exact(YllI YD8 z p len vs b ls rt M H Eq Len L). Qed.
Lemma YllX k1 k2 g idx tail n m tx arr cnt lo hi hp fp sp(s:state 64 F):YllT g n ->walk fields tail=Some m ->YF(YllS k1 k2 g idx tail)<=1000 ->mapped s ->has_heap s ->fielded tx arr cnt lo hi hp fp sp s ->(forall i,eval s idx=Some(ValWord i) ->w2n i<w2n cnt) ->once s(YllS k1 k2 g idx tail)(3000+(YllC+(n+m))).
Proof.
intros En W Few_steps M H(P&O&Tx&A&D&T0&T1&T2&T3)Few;unfold YllS;pose proof(w2n_lt hp)as Top.
assert(Arg:forall vs b ls rt,extra.OPT_MMAP(eval s)[Var Local(strlit "arr");idx]=Some vs ->lookup_code Yi(strlit "tx_list_item")vs=Some(b,(ls,rt)) ->exists i,vs=[ValWord arr;ValWord i] /\w2n i<w2n cnt).
{ intros vs b ls rt V L;cbn[extra.OPT_MMAP eval]in V;unfold Ya in A;rewrite A in V;destruct(eval s idx)as[vi|]eqn:I;[|discriminate V];injection V as<-.
destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(_&_&Sh);cbn[List.map snd]in Sh;injection Sh as Sh;destruct(YllR vi Sh)as(i& ->).
exists i;split;[reflexivity|exact(Few i eq_refl)]. }
refine(Y3O _ _ _ _ _ _(Ylki YD8 Yzd k1 _ _ _ _ YllC(1000+(n+m))s _ _ M H)_).
- intros vs b ls rt V L;rewrite(proj1 M)in L;destruct(Arg _ _ _ _ V L)as(i& -> &Lt);destruct(D(w2n i)Lt)as(p&q&Ds&D1&D2&D3).
rewrite n2w_w2n in Ds;refine(YllG YD8 s arr i p q lo hi _ _ _ _ M H eq_refl Ds _ _ _ T3 L);lia.
- intros vs b ls rt v z V L Call Mz Hz;rewrite(proj1 M)in L;destruct(Arg _ _ _ _ V L)as(i& -> &Lt);destruct(D(w2n i)Lt)as(p&q&Ds&D1&D2&D3).
rewrite n2w_w2n in Ds;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(-> & -> &_).
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in*end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")i)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhlD c1 z arr i p q hi v M Ac Ic Ds ltac:(lia)ltac:(lia)Call)as(a&r& -> &R1&R2).
assert(Pre:QtE.framed c1 c1 hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBN _ _ _ _ L0 _ _ _ _ _ _ _ Pre Call)as(_&_&Pm&_).
lazymatch goal with|-YRE _ _ ?st _ _=>set(bound:=st)in*end.
refine(Y3O _ _ _ _ _ _(Ylki YD8 Yzd k2 _ _ _ _ n m bound _ _ Mz Hz)_).
+intros vs2 b2 ls2 rt2 V2 L1;rewrite(proj1 Mz:code bound=Yi)in L1.
assert(Vs:vs2=[ValWord a;ValWord r]).
{ cbn[extra.OPT_MMAP eval]in V2;unfold bound in V2;cbn[set_var set_locals locals]in V2;rewrite FLOOKUP_UPDATE in V2;destruct(decide _)as[_|Ne]in V2;[|contradiction].
cbn in V2;injection V2 as<-;reflexivity. }
exact(En bound a r hp fp sp vs2 b2 ls2 rt2 Mz Hz Pm O ltac:(lia)ltac:(lia)Vs L1).
+intros vs2 b2 ls2 rt2 v2 z2 _ _ _ Mz2 Hz2;apply(walk_ok YD8 Yzd fields(YllB YD8)tail m _ W);[exact Mz2|exact Hz2].
+unfold YF;cbn[operand_steps List.fold_right];lia.
- unfold YllS in Few_steps;lia.
Qed.
Lemma YllY(s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC7,s)=(None,t) ->forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Above Low.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ access_decl L)as(-> &_&_).
destruct(YbBp(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCB _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(Yi6 a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Lemma YllZ tx arr cnt lo hi hp fp sp next(s t:state 64 F):fielded tx arr cnt lo hi hp fp sp s ->YaH t next fp sp ->YbA next fp sp ->w2n hp<=w2n next ->FLOOKUP(locals t)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->FLOOKUP(locals t)(strlit "arr")=FLOOKUP(locals s)(strlit "arr") -> (forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->fielded tx arr cnt lo hi next fp sp t.
Proof.
intros(P&O&Tx&A&D&T0&T1&T2&T3)Pt Ot Up Lt La Mem;pose proof(w2n_lt hp).
split;[exact Pt|split;[exact Ot|split;[unfold Ya;rewrite Lt;exact Tx|split;[unfold Ya;rewrite La;exact A|split;[|repeat split;first[assumption|lia]]]]]].
apply(descriptors_frame s t arr(w2n cnt)lo hi D ltac:(lia));intros a B1 B2;apply Mem;lia.
Qed.
Lemma Ylla tx arr cnt lo hi hp fp sp(s t:state 64 F):mapped s ->fielded tx arr cnt lo hi hp fp sp s ->evaluate(YEo,s)=(None,t) ->exists next,fielded tx arr cnt lo hi next fp sp t.
Proof.
intros M Fi E;pose proof Fi as(P&O&Tx&A&D&T0&T1&T2&T3).
assert(Keep:exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ pose proof E as E1;unfold YEo in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E1;try discriminate E1.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E1.
2:{ rewrite evaluate_eqn in E1;injection E1 as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhl _ _ _ _ _ _ _ E1)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtE.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBN _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YI _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCC bound last _ _ _ _ Mb Pm O Tb ltac:(lia)Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]];intros a A1 A2.
change(memory last a=memory s a);rewrite(YllY bound last _ _ _ _ Mb Pm O Tb ltac:(lia)Body a A1 A2).
apply Below;destruct O as(_&O1&O2&_);lia. }
destruct Keep as(next&P1&O1&Up&Mem);exists next;refine(YllZ _ _ _ _ _ _ _ _ _ s t Fi P1 O1 Up _ _ Mem).
- exact(QaO.Ybf(strlit "tx")YEo eq_refl _ _ _ E Logic.I).
- exact(QaO.Ybf(strlit "arr")YEo eq_refl _ _ _ E Logic.I).
Qed.
Definition Yllb:=match YP1 with If _(Seq a(Seq b _))_=>Seq a b|_=>panLang.Skip end.
Definition Yllc:=match YP1 with If _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))_=>q|_=>panLang.Skip end.
Definition YGA:exp 64:=match YP1 with If _(Seq _(Seq _(DecCall _ _ _[_;e]_)))_=>e|_=>panLang.Const(n2w 0)end.
Example blob_shape:exists a b,Yllb=Seq a b/\YP1=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w 3)))(Seq a(Seq b(YllS(strlit "bl")(strlit "bh")(strlit "decode_blob_hashes")YGA Yllc)))panLang.Skip/\ YGA=Op asm.Add[Var Local(strlit "k");panLang.Const(n2w 1)].
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Definition Ylld:=match YXp with If _(DecCall _ _ _ _(DecCall _ _ _ _ q))_=>q|_=>panLang.Skip end.
Example grant_shape:YXp=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w 4)))(YllS(strlit "aul")(strlit "au")(strlit "decode_authorizations")(Var Local(strlit "k"))Ylld)panLang.Skip.
Proof. reflexivity. Qed.
Example access_shape:YbC8=YllS(strlit "al")(strlit "acc")(strlit "decode_access_list")(Var Local(strlit "k"))YbC6.
Proof. reflexivity. Qed.
Lemma Ylle(s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(Yllb,s)=(None,t) ->YaH t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P Tx Room E;pose proof(w2n_lt hp)as Hfit;destruct(Ya1 _ _ _ _ E)as(a&Scalar&Put).
destruct(YbBy _ _ _ _(proj1 M)Tx Scalar)as(Ta&MG&val&V&Len).
destruct(Yen2 a t _ _(tx+n2w 224)%w val(YI _ _ _ _ Scalar M)(Ybh _ _ _ _ Ta)V Put)as(G&Keep).
split;[unfold YaH;rewrite G,(f_equal snd MG:globals a=globals s);exact P|].
intros c L1 L2;rewrite Keep;[exact(f_equal(fun mg=>fst mg c)MG)|rewrite Yo by lia;lia].
Qed.
Definition Yllf p:N:=match walk fields p with Some n=>n|None=>0 end.
Definition Yllg:N:=Eval vm_compute in 3000+(YllC+(YllL+Yllf YbC6)).
Definition Yllh:N:=Eval vm_compute in 1+(Yllf(match Yllb with Seq a _=>a|_=>panLang.Skip end)+(1+(Yllf(match Yllb with Seq _ b=>b|_=>panLang.Skip end)+(3000+(YllC+(YllD+Yllf Yllc)))))).
Definition Ylli:N:=Eval vm_compute in 3000+(YllC+(YllM+Yllf Ylld)).
Definition Yllj:N:=Eval vm_compute in Yllf YbBj.
Definition Yllk:N:=100+(Yllg+(Yllh+(Ylli+Yllj))).
Lemma Ylll(s:state 64 F):mapped s ->has_heap s ->once s panLang.Skip 1.
Proof. intros M H;exact(leaf_here YD8 Yzd panLang.Skip s eq_refl eq_refl M H). Qed.
Lemma seq_run(a b:prog 64)(s u v:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,v) ->evaluate(Seq a b,s)=(None,v).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma equal_guard(s:state 64 F)key c w tag:eval s(Cmp asm.Equal(Var Local key)(panLang.Const c))=Some(ValWord w) ->w<>n2w 0 ->Ya s key tag ->tag=c.
Proof.
intros E Nz T;cbn[eval]in E;unfold Ya in T;rewrite T in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(tag=c))eqn:B in E;[apply bool_decide_spec in B;exact B|injection E as<-;contradiction].
Qed.
Theorem Yllm tx arr cnt lo hi hp fp sp tag(s:state 64 F):mapped s ->has_heap s ->fielded tx arr cnt lo hi hp fp sp s ->Ya s(strlit "t")tag ->(forall k,Ya s(strlit "k")k ->w2n k<=8) ->9<=w2n cnt ->(tag=n2w 3 \/tag=n2w 4 ->11<=w2n cnt) ->once s(Seq YEo after_access)Yllk.
Proof.
intros M H Fi Tg K Nine Late.
assert(C:code s=Yi)by exact(proj1 M).
refine(Y3O _ _ _ _ _ _(seq_here YD8 Yzd YEo after_access(10+Yllg)(60+(Yllh+(Ylli+Yllj)))s _ _ M H)_);[| |unfold Yllk;lia].
{ refine(Y3O _ _ _ _ _ _(Yll7 YD8 Yzd _ YbC8 panLang.Skip Yllg 1 s _ _)_).
- intros w _ _;rewrite access_shape;refine(Y3O _ _ _ _ _ _(YllX _ _ _ _ _ _(Yllf YbC6)tx arr cnt lo hi hp fp sp s YllU _ _ M H Fi _)_);[vm_compute;reflexivity|vm_compute;discriminate| |vm_compute;discriminate].
intros i I;cbn[eval]in I;pose proof(K i I);lia.
- intros _;exact(Ylll s M H).
- unfold YF,Yllg;cbn[operand_steps];lia. }
intros u E Mu Hu;destruct(Ylla _ _ _ _ _ _ _ _ s u M Fi E)as(next&Fu).
assert(Tu:Ya u(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YEo eq_refl _ _ _ E Logic.I);exact Tg).
assert(Ku:forall k,Ya u(strlit "k")k ->w2n k<=9).
{ intros k Hk;destruct(classical_dec(tag=n2w 0))as[Z|Nz].
- assert(u=s).
{ unfold YEo in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in Tg;rewrite Tg,Z in E;cbn in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity. }
subst u;pose proof(K k Hk);lia.
- destruct(YhlL s u tag M Tg Nz E)as(k0&Hk0).
assert(Arm:evaluate(YbC8,s)=(None,u)).
{ unfold YEo in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in Tg;rewrite Tg in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(tag=n2w 0))eqn:B in E;[apply bool_decide_spec in B;contradiction|exact E]. }
pose proof(YhZ(strlit "k")YbC8 1 eq_refl s k0 Hk0)as Next;rewrite Arm in Next;cbn[snd]in Next;unfold Ya in Hk;pose proof(eq_trans(eq_sym Hk)Next)as Eq;injection Eq as ->.
pose proof(K k0 Hk0);rewrite Yo by(pose proof(w2n_lt(n2w 0:word 64));change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite following_access.
refine(Y3O _ _ _ _ _ _(seq_here YD8 Yzd YP1(Seq YXp YbBj)(10+Yllh)(30+(Ylli+Yllj))u _ _ Mu Hu)_);[| |lia].
{ destruct blob_shape as(a&b&Bs&Sh&Ix);rewrite Sh.
refine(Y3O _ _ _ _ _ _(Yll7 YD8 Yzd _ _ panLang.Skip Yllh 1 u _ _)_).
- intros w G Nz;pose proof(Late(or_introl(equal_guard _ _ _ _ _ G Nz Tu)))as Many.
pose proof Bs as Bs';unfold Yllb in Bs';cbv[YP1 after_access prefix_target YbC9 YzL Yh guestFn_decode_transaction_rlp body]in Bs'.
injection Bs' as Ea Eb.
refine(Y3O _ _ _ _ _ _(seq_here YD8 Yzd a _(Yllf a) (1+(Yllf b+(3000+(YllC+(YllD+Yllf Yllc)))))u _ _ Mu Hu)_).
+apply(walk_ok YD8 Yzd fields(YllB YD8)a);[rewrite<-Ea;vm_compute;reflexivity|exact Mu|exact Hu].
+intros u1 E1 M1 H1;apply seq_here;[apply(walk_ok YD8 Yzd fields(YllB YD8)b);[rewrite<-Eb;vm_compute;reflexivity|exact M1|exact H1]| |exact M1|exact H1].
intros u2 E2 M2 H2;pose proof(seq_run _ _ _ _ _ E1 E2)as Run;rewrite<-Bs in Run.
pose proof Fu as(P&O&Tx&A&D&T0&T1&T2&T3).
destruct(Ylle u u2 tx next fp sp Mu P Tx ltac:(lia)Run)as(P2&Mem).
refine(YllX _ _ _ _ _ _(Yllf Yllc)tx arr cnt lo hi next fp sp u2 YllW _ _ M2 H2 _ _);[vm_compute;reflexivity|vm_compute;discriminate| |].
*refine(YllZ _ _ _ _ _ _ _ _ _ u u2 Fu P2 O ltac:(lia)_ _ Mem);[exact(QaO.Ybf(strlit "tx")Yllb eq_refl _ _ _ Run Logic.I)|exact(QaO.Ybf(strlit "arr")Yllb eq_refl _ _ _ Run Logic.I)].
*intros i I;rewrite Ix in I;cbn[extra.OPT_MMAP eval]in I;rewrite(QaO.Ybf(strlit "k")Yllb eq_refl _ _ _ Run Logic.I)in I.
destruct(FLOOKUP(locals u)(strlit "k"))as[[[k]| |]|]eqn:Kk in I;try discriminate I.
cbn in I;injection I as<-;pose proof(Ku k Kk);lazymatch goal with|-w2n(k+?x)%w<_=>change x with(n2w 1:word 64)end;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite<-Ea,<-Eb;vm_compute;discriminate.
- intros _;exact(Ylll u Mu Hu).
- unfold YF,Yllh;cbn[operand_steps];lia. }
intros v Ev Mv Hv.
refine(Y3O _ _ _ _ _ _(seq_here YD8 Yzd YXp YbBj(10+Ylli)Yllj v _ _ Mv Hv)_);[| |lia].
2:{ intros z _ Mz Hz;apply(walk_ok YD8 Yzd fields(YllB YD8)YbBj);[vm_compute;reflexivity|exact Mz|exact Hz]. }
rewrite grant_shape;refine(Y3O _ _ _ _ _ _(Yll7 YD8 Yzd _ _ panLang.Skip Ylli 1 v _ _)_).
- intros w G Nz.
assert(Tv:Ya v(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YP1 eq_refl _ _ _ Ev Logic.I);exact Tu).
pose proof(equal_guard _ _ _ _ _ G Nz Tv)as Four;pose proof(Late(or_intror Four))as Many;subst tag.
rewrite(YbCW u Tu)in Ev;injection Ev as<-.
refine(Y3O _ _ _ _ _ _(YllX _ _ _ _ _ _(Yllf Ylld)tx arr cnt lo hi next fp sp u YllV _ _ Mv Hv Fu _)_);[vm_compute;reflexivity|vm_compute;discriminate| |vm_compute;discriminate].
intros i I;cbn[eval]in I;pose proof(Ku i I);lia.
- intros _;exact(Ylll v Mv Hv).
- unfold YF,Ylli;cbn[operand_steps];lia.
Qed.
End Arms.
End Qdvu.
Module Qdvv.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q6F Q7U QWH Qa6 QaM.
Import Qa0a QxW QaWP Qas QcFu QcFw Qap QaA QbY Qe3 QaR QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import Q52 QhP QcL QdW4 Qdqq Qdtr Qdvm Qdvn QcFv.
Import Qdvo QcFw Qa0b QDW Qdtp Qdvs Qdvt Qb3e Qro Q9j Q1s QaP Qdvu Qdvr QAo Qmr Q1B Qcz QaN Qku QcFz Qb3d.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Fixpoint first_marked mk(p:prog 64):option(prog 64):=if mk p:bool then Some p else match p with|Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>first_marked mk q|_=>None end.
Lemma Ylln {F} mk target(u:state 64 F)p s q:caller_path mk target u p s ->first_marked mk p=Some q ->target=q.
Proof. intro Path;induction Path as[Mk|k sh e b s v Mk V Sh Path IH|a b s mid Mk E Path IH|k sh f args b s pc ls rt v mid Mk En E S1 S2 Path IH];intro Q;[destruct target|..];cbn[first_marked]in Q;rewrite Mk in Q;first[injection Q as<-;reflexivity|exact(IH Q)]. Qed.
Fixpoint through(mk mk2:prog 64 ->bool)p:bool:=if mk p then true else negb(mk2 p) &&match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>through mk mk2 q|_=>true end.
Lemma Yllo {F} mk mk2 target target2(x u:state 64 F)p s:caller_path mk target x p s ->through mk mk2 p=true ->caller_path mk2 target2 u target x ->caller_path mk2 target2 u p s.
Proof.
intros Path;induction Path as[Mk|k sh e b s v Mk V Sh Path IH|a b s mid Mk E Path IH|k sh f args b s pc ls rt v mid Mk En E S1 S2 Path IH];intros T P2;[exact P2|..];cbn[through]in T;rewrite Mk in T;apply andb_true_iff in T as(T1&T2);apply negb_true_iff in T1.
- exact(after_dec _ _ _ _ _ _ _ _ _ T1 V Sh(IH T2 P2)).
- exact(after_seq _ _ _ _ _ _ _ T1 E(IH T2 P2)).
- exact(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1 En E S1 S2(IH T2 P2)).
Qed.
  Definition Yllp c m:prog 64:=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w c)))(panLang.Assign Local(strlit "nfields")(panLang.Const(n2w m)))panLang.Skip.
Definition Yllq:prog 64:=Seq(panLang.Assign Local(strlit "t")(Var Local(strlit "b0")))(Seq(Yllp 1 11)(Seq(Yllp 2 12)(Seq(Yllp 3 14)(Yllp 4 13)))).
Definition Yllr {F}(s:state 64 F):=exists tag nf:word 64,Ya s(strlit "t")tag/\Ya s(strlit "nfields")nf/\9<=w2n nf/\(tag=n2w 3 \/tag=n2w 4 ->11<=w2n nf).
Lemma Ylls {F} c m(s u:state 64 F)tag nf:c<=4 ->evaluate(Yllp c m,s)=(None,u) ->Ya s(strlit "t")tag ->Ya s(strlit "nfields")nf ->Ya u(strlit "t")tag/\Ya u(strlit "nfields")(if decide(tag=n2w c)then n2w m else nf).
Proof.
intros Small E T N;unfold Yllp in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in T,N;rewrite T in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(tag=n2w c))as[Eq|Ne].
- rewrite(proj2(bool_decide_spec _)Eq)in E;change(evaluate(panLang.Assign Local(strlit "nfields")(panLang.Const(n2w m)),s)=(None,u))in E.
destruct(YcZ _ _ _ _ E)as(x&X& ->);cbn[eval]in X;injection X as<-;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity].
- destruct(bool_decide(tag=n2w c))eqn:B in E;[apply bool_decide_spec in B;contradiction|].
change(evaluate(panLang.Skip,s)=(None,u))in E;rewrite evaluate_eqn in E;injection E as<-;split;assumption.
Qed.
Lemma Yllt {F}(s u:state 64 F)nf:Ya s(strlit "nfields")nf ->9<=w2n nf ->evaluate(Yllq,s)=(None,u) ->Yllr u.
Proof.
intros N Nine E;destruct(Ya1 _ _ _ _ E)as(s0&A&E1);destruct(YcZ _ _ _ _ A)as(x&X& ->);cbn[eval]in X;assert(Word_x:exists b,x=ValWord b).
{ destruct(Ya1 _ _ _ _ E1)as(s1&F1&_);unfold Yllp in F1;rewrite evaluate_eqn in F1;cbn[evaluate_body eval set_var set_locals locals]in F1;rewrite FLOOKUP_UPDATE in F1.
destruct(decide _)as[_|Ne]in F1;[|contradiction];destruct x as[[b]| |];[exists b;reflexivity|discriminate F1|discriminate F1]. }
destruct Word_x as(b& ->).
lazymatch type of E1 with evaluate(_,?st)=_=>assert(T0:Ya st(strlit "t")b)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(N0:Ya st(strlit "nfields")nf)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N)end.
destruct(Ya1 _ _ _ _ E1)as(s1&F1&E2);destruct(Ylls 1 _ _ _ _ _ ltac:(lia)F1 T0 N0)as(T1&N1).
destruct(Ya1 _ _ _ _ E2)as(s2&F2&E3);destruct(Ylls 2 _ _ _ _ _ ltac:(lia)F2 T1 N1)as(T2&N2).
destruct(Ya1 _ _ _ _ E3)as(s3&F3&E4);destruct(Ylls 3 _ _ _ _ _ ltac:(lia)F3 T2 N2)as(T3&N3).
destruct(Ylls 4 _ _ _ _ _ ltac:(lia)E4 T3 N3)as(T4&N4).
do 2 eexists;split;[exact T4|split;[exact N4|]].
repeat match goal with|-context[decide ?P]=>destruct(decide P)end;split;try solve[assumption|vm_compute;discriminate|intros _;vm_compute;discriminate];intros[Eq|Eq];contradiction.
Qed.
Section Decoder.
Context {F:Type}.
Local Abbreviation once:=(@YRE F YD8 Yzd).
Definition Yllu(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition Yllv:N:=Eval vm_compute in Yllu(spine fields YbC9 Yllk YKq).
Theorem Yllw tx h cnt lo hi hp fp sp(s:state 64 F):mapped s ->has_heap s ->YsZ small s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n h ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) ->Ysv s h(w2n cnt)lo hi ->hi<=w2n h ->w2n h+w2n cnt*16<=w2n hp ->hi-lo<=YJ9 ->Yllr s ->once s YKq Yllv.
Proof.
intros M H Good P O Tx T0 Lst D Hi T1 Len(tag&nf0&Tg&Nf0&Nine&Late).
refine(spine_ok YD8 Yzd fields(YllB YD8)YbC9 Yllk YKq Yllv s _ M H _);[vm_compute;reflexivity|].
intros target pre Path Mp Hp;assert(target=Seq YEo after_access)as->by(exact(Ylln _ _ _ _ _ _ Path eq_refl)).
destruct(YfM _ _ _ _ _ Path)as(z&Run&Same).
destruct(YenD s z tx hp fp sp M Good P O Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaH pre hp fp sp)by(unfold YaH in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(YfXB(strlit "tx")_ _ _ _ _ Path ltac:(vm_compute;reflexivity));exact Tx).
assert(Gp:Ya pre(strlit "t")tag)by(unfold Ya;rewrite(YfXB(strlit "t")_ _ _ _ _ Path ltac:(vm_compute;reflexivity));exact Tg).
destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfXB _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhlK _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0;unfold Ya in Nf0;rewrite Nf0 in G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf0).
{ destruct(decide(cnt=nf0))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf0))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf0.
pose proof(YfXA(strlit "k")_ _ _ _ _ Path 0 18446744073709551615 6 8 k_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
pose proof(w2n_lt hp)as Hfit.
assert(Dp:Ysv pre h(w2n cnt)lo hi)by(apply(descriptors_frame s pre h(w2n cnt)_ _ D ltac:(lia));intros a A1 A2;apply Kp;lia).
refine(Yllm tx h cnt lo hi hp fp sp tag pre Mp Hp _ Gp _ Nine Late).
- split;[exact Pp|split;[exact O|split;[exact Tp|split;[exact Arr|split;[exact Dp|repeat split;lia]]]]].
- intros kk Hk;pose proof(Kr kk Hk);lia.
Qed.
Definition Yllx:N:=100+(list_flat+Yllv).
Definition Ylly:N:=Eval vm_compute in match first_marked(fun p=>match p with Seq(panLang.Store _ _)(Seq(If _ _ _)q)=>Yfu "lst" q|_=>false end)YQ3 with Some q=>Yllu(spine fields(Yfu "lst")Yllx q)|None=>0 end.
Definition Yllz:N:=1000+YllC.
Definition Ylm0(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "rlp_decode_fully")|_=>false end.
Definition clear_flat:N:=Eval vm_compute in Yllu(spine fields Ylm0(1+(Yllz+Ylly))YQ3).
Definition Ylm1:N:=Eval vm_compute in Yllu(spine fields(Yfu "tx")(100+(84+clear_flat))YzL).
Example tags_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 sh3 g1 g2 er ea st3a st3b eg ega,YQ3=Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1(Dec(strlit "t")sh2(panLang.Const(n2w 0))(Dec(strlit "nfields")sh3(panLang.Const(n2w 9)) (Seq(Yemv g1 Yllq g2 er ea) (Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD0)))))))) /\QaO.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaO.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true/\YF(Yemv g1 Yllq g2 er ea)<=200/\YF(If g2(Yemu(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea))<=200/\YF(Raise er ea)<=200/\floor_ok(Raise er ea)=true/\spine fields(Yfu "lst")Yllx(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbD0))=Some Ylly.
Proof. do 18 eexists;split;[reflexivity|repeat split;vm_compute;first[reflexivity|discriminate]]. Qed.
Lemma Ylm2 mk target(u:state 64 F)p s:caller_path mk target u p s ->mapped s ->decls_good small p=true ->YsZ small s ->YsZ small u.
Proof. intros Path M D G;exact(proj1(YcM8 small Yemz p s target u(proj1 M)D G(cut_path_reaches _ _ _ _ _ Path))). Qed.
Lemma Ylm3(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YJ9 ->Ylkb YD8 Yzd s(Yh guestFn_rlp_list_to_slices)list_flat.
Proof. refine(Ylkp panLang.Skip 0 1 0 0 YD8 _ _ _ _ s p len);vm_compute;discriminate. Qed.
Lemma Ylm4 tx ta tm flag rem lo hi hp fp sp(s:state 64 F):mapped s ->has_heap s ->YsZ small s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord ta;ValWord tm;ValWord rem]) ->lo<=w2n ta ->w2n ta+w2n tm<=hi ->hi<=w2n hp ->hi-lo<=YJ9 ->Yllr s ->once s YbD0 Yllx.
Proof.
intros M H Good P O Tx T0 Top Lo Hi Hh Len Kinds.
change YbD0 with(DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]YKq).
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]=Some vs ->vs=[ValWord ta;ValWord tm]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Top in A;cbn in A;injection A as<-;reflexivity. }
refine(Y3O _ _ _ _ _ _(Ylki YD8 Yzd(strlit "lst")_ _ _ _ list_flat Yllv s _ _ M H)_);[| |unfold Yllx;apply N.add_le_mono_r;vm_compute;discriminate].
- intros vs b ls rt A L;rewrite(Arg vs A)in L;rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ Qb3d.slices_lookup L)as(-> & -> &_).
lazymatch goal with|-Ylkb _ _ ?st _ _=>refine(Ylm3 st ta tm M H _ _ eq_refl ltac:(lia))end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs b ls rt out mid A L Call Mm Hm;rewrite(Arg vs A)in L;rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ Qb3d.slices_lookup L)as(-> & -> &_).
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in Call end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycls c mid _ fp sp ta tm out M P O Pc Lc ltac:(lia)Call)as(cnt& -> &D).
destruct(YbBD c mid _ fp sp _ M P O Call)as(cnt' &Eq&_&SliceRoom&P2&O2&_).
injection Eq as<-.
lazymatch goal with|-YRE _ _ ?st _ _=>set(second:=st)in*end.
refine(Yllw tx hp cnt lo hi _ fp sp second Mm Hm _ P2 O2 _ T0 _ _ Hh SliceRoom Len _).
+unfold second;cbn[set_var set_locals locals];exact(YcM2 small(locals s)(strlit "lst")_ Good eq_refl).
+unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx.
+unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exact(Yemy second _ _ _ _ _ _ D Lo Hi).
+destruct Kinds as(tag&nf&K1&K2&K3);exists tag,nf;split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K1|split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K2|exact K3]].
Qed.
Lemma Ylm5 a1 a2 st rm(s:state 64 F):mapped s ->has_heap s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->w2n st+w2n rm<dimword 64 ->w2n rm<=YJ9 ->once s(Yemu a1 a2)(YF(Yemu a1 a2)+YllC).
Proof.
intros M H E1 E2 Fit Len;unfold Yemu;apply Yll6;[|vm_compute;reflexivity|intros d h Bad;discriminate Bad|exact M|exact H].
intros vs b ls rt A L;cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-;rewrite(proj1 M)in L.
exact(YllH YD8 s st rm _ b ls rt M H eq_refl Fit Len L).
Qed.
Lemma Ylm6 src n g1 g2 er ea(s:state 64 F):mapped s ->has_heap s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->1<=w2n n ->w2n src+w2n n<dimword 64 ->w2n n<=YJ9 ->YF(Yemv g1 Yllq g2 er ea)<=200 ->YF(If g2(Yemu(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea))<=200 ->YF(Raise er ea)<=200 ->floor_ok(Raise er ea)=true ->once s(Yemv g1 Yllq g2 er ea)Yllz.
Proof.
intros M H Ps Ls One_n Fit Len S1 S2 S3 Fl;unfold Yemv in*.
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
assert(W1:w2n(src+n2w 1)%w=w2n src+1)by(rewrite Yo by lia;reflexivity).
assert(W2:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);reflexivity).
refine(Y3O _ _ _ _ _ _(Yll7 YD8 Yzd _ _ _(400+YllC)(500+YllC)s _ _)_).
- intros w _ _;refine(Y3O _ _ _ _ _ _(seq_here YD8 Yzd _ Yllq _(Yllu(walk fields Yllq))s(Ylm5 _ _ _ _ s M H E1 E2 ltac:(lia)ltac:(lia))_ M H)_).
+intros u _ Mu Hu;apply(walk_ok YD8 Yzd fields(YllB YD8)Yllq);[vm_compute;reflexivity|exact Mu|exact Hu].
+assert(T:Yllu(walk fields Yllq)<=200)by(vm_compute;discriminate);assert(U:YF(Yemu(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))<=100)by(vm_compute;discriminate);lia.
- intros _;refine(Y3O _ _ _ _ _ _(Yll7 YD8 Yzd _ _ _(100+YllC)200 s _ _)_).
+intros w _ _;refine(Y3O _ _ _ _ _ _(Ylm5(Var Local(strlit "p"))(Var Local(strlit "len"))src n s M H Ps Ls Fit Len)_).
assert(U:YF(Yemu(Var Local(strlit "p"))(Var Local(strlit "len")))<=100)by(vm_compute;discriminate);lia.
+intros _;refine(Y3O _ _ _ _ _ _(leaf_here YD8 Yzd(Raise er ea)s eq_refl Fl M H)S3).
+lia.
- unfold Yllz;lia.
Qed.
Theorem Ylm7 src n tx hp fp sp(s:state 64 F):mapped s ->has_heap s ->YsZ small s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->1<=w2n n ->w2n n<=YJ9 ->w2n src+w2n n<=w2n tx ->w2n tx+400<=w2n hp ->once s YQ3 clear_flat.
Proof.
intros M H Good P O Tx Ps Ls Pos Len Low T0;pose proof(w2n_lt hp)as Hfit.
destruct tags_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&sh3&g1&g2&er&ea&st3a&st3b&eg&ega&Sh&Fp&Fl&S1&S2&S3&Fr&Rs).
refine(spine_ok YD8 Yzd fields(YllB YD8)Ylm0(1+(Yllz+Ylly))YQ3 clear_flat s _ M H _);[vm_compute;reflexivity|].
intros target x PathX Mx Hx.
pose proof PathX as Q;rewrite Sh in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&V2&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&V3&Q6).
cbn[eval]in V2,V3;injection V2 as<-;injection V3 as<-.
pose proof(Ylln _ _ _ _ _ _ Q6 eq_refl)as Tg;subst target.
pose proof(YUh _ _ _ _ Q6 eq_refl)as Ex.
destruct(Ybl _ _ _ _ St1)as(K1&_);destruct(Ybl _ _ _ _ St2)as(K2&_).
assert(Px:Ya x(strlit "p")src).
{ rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;change(FLOOKUP(locals u1)(strlit "p")=Some(ValWord src));rewrite(QaO.Ybf _ _ Fp _ _ _ Mz Logic.I);exact Ps. }
assert(Lx:Ya x(strlit "len")n).
{ rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;change(FLOOKUP(locals u1)(strlit "len")=Some(ValWord n));rewrite(QaO.Ybf _ _ Fl _ _ _ Mz Logic.I);exact Ls. }
assert(Tx0:Ya x(strlit "t")(n2w 0))by(rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Nx:Ya x(strlit "nfields")(n2w 9))by(rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
clear Ex Q Q1 Q2 Q3 Q4 Q5 Q6.
apply seq_here;[exact(Ylm6 src n g1 g2 er ea x Mx Hx Px Lx Pos ltac:(lia)Len S1 S2 S3 Fr)| |exact Mx|exact Hx].
intros y Disp My Hy.
destruct(Yemx x y src n g1 Yllq g2 er ea Mx Px Lx ltac:(vm_compute;reflexivity)Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Kinds:Yllr y).
{ pose proof Disp as D0;unfold Yemv in D0;rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(eval x g1)as[[[w]|fs|nm fs]|];try discriminate D0;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya1 _ _ _ _ D0)as(u&C&R);refine(Yllt u y(n2w 9)_ ltac:(vm_compute;discriminate)R).
unfold Ya;rewrite(QaO.Ybf(strlit "nfields")(Yemu _ _)eq_refl _ _ _ C Logic.I);exact Nx.
- rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(eval x g2)as[[[w2]|fs|nm fs]|];try discriminate D0;destruct(negb(bool_decide(w2=n2w 0))).
+exists(n2w 0),(n2w 9);split;[unfold Ya;rewrite(QaO.Ybf(strlit "t")(Yemu _ _)eq_refl _ _ _ D0 Logic.I);exact Tx0|split;[unfold Ya;rewrite(QaO.Ybf(strlit "nfields")(Yemu _ _)eq_refl _ _ _ D0 Logic.I);exact Nx|split;[vm_compute;discriminate|]]].
intros[Bad|Bad];apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad.
+rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(FLOOKUP(eshapes x)er),(eval x ea);try discriminate D0;destruct(_&&_)%bool in D0;discriminate D0. }
refine(spine_ok YD8 Yzd fields(YllB YD8)(Yfu "lst")Yllx _ Ylly y Rs My Hy _).
intros target b PathB Mb Hb;pose proof(Ylln _ _ _ _ _ _ PathB eq_refl)as Tg;subst target.
assert(Path2:caller_path(Yfu "lst")YbD0 b YQ3 s).
{ refine(Yllo Ylm0(Yfu "lst")_ _ x b YQ3 s PathX ltac:(vm_compute;reflexivity)_).
exact(after_seq _ _ _ _ _ _ _ eq_refl Disp PathB). }
destruct(path_seq _ _ _ _ _ _ PathB eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YUh _ _ _ _ Q9 slices_marked)as Eb;pose proof(guard_skip _ _ _ _ _ Gd)as E3;rewrite E3 in Eb.
destruct(Ybl _ _ _ _ St3)as(K3&_).
assert(Lb:locals b=locals y)by(rewrite Eb;exact K3).
destruct decoder_prefix_checks as(_&Second&_&Heap2&_).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path2 Second M(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P O)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M)Heap2)as H1.
assert(Hh:h=hp).
{ pose proof(proj1 Pb)as G;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in G;rewrite H1 in G;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in G;rewrite(proj1 P)in G;injection G;auto. }
subst h.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yo by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAu st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
refine(Ylm4 tx ta tm flag rm(w2n src)(w2n src+w2n n)hp f sp' b Mb Hb _ Pb Ob _ T0 _ ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)_).
- exact(Ylm2 _ _ _ _ _ Path2 M ltac:(vm_compute;reflexivity)Good).
- unfold Ya;rewrite(YfXB(strlit "tx")_ _ _ _ _ Path2 ltac:(vm_compute;reflexivity));exact Tx.
- rewrite Lb;exact Ty.
- destruct Kinds as(tag&nf&A1&A2&A3);exists tag,nf;unfold Ya in*;rewrite Lb;auto.
Qed.
Theorem Ylm8 src n hp0 fp0 sp0(s:state 64 F):mapped s ->has_heap s ->YsZ small s ->YaH s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->w2n n<=YJ9 ->once s YzL Ylm1.
Proof.
intros M H Good P0 O0 Ps Ls Room Len.
refine(spine_ok YD8 Yzd fields(YllB YD8)(Yfu "tx")(100+(84+clear_flat))YzL Ylm1 s _ M H _);[vm_compute;reflexivity|].
intros target a Path1 Ma Ha.
assert(Pos:1<=w2n n).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof Path1 as Q;rewrite Sh in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u&G&_);pose proof(YhlK _ _ _ _ _ G)as G0.
destruct(N.eq_dec(w2n n)0)as[Z|];[|lia];exfalso;assert(n=n2w 0)as->by(rewrite<-(n2w_w2n n),Z;reflexivity).
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite(proj2(bool_decide_spec _)eq_refl)in G0;injection G0 as G0;vm_compute in G0;discriminate G0. }
pose proof(Ylln _ _ _ _ _ _ Path1 tx_alloc_path)as Tg;subst target.
destruct decoder_prefix_checks as(First&_).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path1 First M(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P0 O0)))))as(tx&fp&sp&P&O).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as G;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in G;rewrite H0 in G;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in G;rewrite(proj1 P0)in G;injection G;auto. }
subst tx.
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(YfXB(strlit "p")_ _ _ _ _ Path1 ltac:(vm_compute;reflexivity));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(YfXB(strlit "len")_ _ _ _ _ Path1 ltac:(vm_compute;reflexivity));exact Ls).
pose proof(Ylm2 _ _ _ _ _ Path1 M ltac:(vm_compute;reflexivity)Good)as Ga.
refine(Y3O _ _ _ _ _ _(Ylkj YD8 Yzd(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YQ3 84 clear_flat a Ylkq _ _ Ma Ha)_);[vm_compute;reflexivity| |apply N.add_le_mono_r;vm_compute;discriminate].
intros vs pc ls rt v allocated Args L Alloc Mz Hz;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAp _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch goal with|-YRE _ _ ?st _ _=>set(first:=st)in*end.
change(w2n(n2w 400:word 64))with 400 in RoomT.
refine(Ylm7 src n hp0 _ fp sp first Mz Hz _ P1 O1 _ _ _ Pos Len Room RoomT).
- unfold first;cbn[set_var set_locals locals];exact(YcM2 small(locals a)(strlit "tx")_ Ga eq_refl).
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa.
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La.
Qed.
End Decoder.
End Qdvv.
Module Qdvw.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import QdB ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a Qas Qap QaA QbY Qe3 QaR QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW4 Qdqq Qdtr.
Import Qdvo QDW Qdtp Qdvs Qdvt Qb3e Qro QaP Qdvu Qdvr Q1B QaN Qdvv QaVC QcGT QaTp Qan Qa4y QaXc QdJj Qdtt QdQk Qwz QaO QgJ QaFA QiQ QdJn QdW5 Qc6 QcL Qdvm Qdvn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Wrapper.
Context {F:Type}.
Variables C Extra:N.
Lemma Ylm9 key tag ev er ea f args a(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->Ylkb C Extra(set_locals ls(dec_clock s))body a) ->mapped s ->has_heap s ->let p:=panLang.Call(Some(Some(Local,key),Some(tag,(ev,Raise er ea))))f args in YRE C Extra s p(YF p+(a+YF(Raise er ea))).
Proof.
intros P M H p r t k E good W;unfold p in*.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
pose proof(P vs body ls rt eq_refl L)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev0]|];cbn beta iota in W,E;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
- cbn[Yog YiW]in W;injection W as<-.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]|].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);split;[lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+C*room z<=rhs)end;cbn[spare];nia|intros _;exists low;exact Al].
- assert(Hz:has_heap z)by(exact(Y eq_refl)).
assert(Lv:forall w:state 64 F,room w=room z ->has_heap w ->forall r0 t0 k0,evaluate(Raise er ea,w)=(r0,t0) ->source_work YF(Raise er ea)w=Some k0 ->k0=YF(Raise er ea) /\spare Extra r0=Extra/\owed C r0 t0<=C*room z/\(resumes r0=true ->has_heap t0)).
{ intros w Rw Hw r0 t0 k0 E0 W0;rewrite YaW in W0;cbn[work_layer]in W0;injection W0 as<-;split;[apply N.add_0_r|].
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0.
destruct(FLOOKUP(eshapes w)er),(eval w ea);try(injection E0 as<- <-;split;[reflexivity|split;[cbn[owed resumes];lia|discriminate]]).
destruct(_&&_)%bool in E0;injection E0 as<- <-;(split;[reflexivity|split;[cbn[owed resumes];try change(room(empty_locals w))with(room w);rewrite ?Rw;lia|try discriminate;intros _;exact Hw]]). }
destruct(bool_decide(eid=tag))eqn:Tag.
+destruct(FLOOKUP(eshapes s)eid)as[sh|]eqn:Es;[|cbn[Yog YiW]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
destruct(_&&_)%bool in W,E;[|cbn[Yog YiW]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
rewrite<-?YaW in W.
lazymatch type of E with evaluate(_,?w)=_=>destruct(YaD YF(Raise er ea)w)as[h Hh];rewrite Hh in W;destruct(Lv w eq_refl Hz _ _ _ E Hh)as(-> &Sp&Ow&Hv)end.
cbn[Yog YiW]in W;injection W as<-;split;[rewrite Sp;nia|exact Hv].
+cbn[Yog YiW]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];change(room(empty_locals z))with(room z);nia|intros _;exact Hz].
Qed.
End Wrapper.
Section Rounds.
Context {F:Type}.
Local Abbreviation once:=(YRE YD8 Yzd).
Definition YlmA:N:=Eval vm_compute in 100+Ylm1.
Lemma YlmB src n hp fp sp vs b ls rt(s:state 64 F):mapped s ->YaH s hp fp sp ->YbA hp fp sp ->vs=[ValWord src;ValWord n] ->w2n src+w2n n<=w2n hp ->w2n n<=YJ9 ->lookup_code Yi(strlit "decode_transaction")vs=Some(b,(ls,rt)) ->b=Yh guestFn_decode_transaction/\Ylkb YD8 Yzd(set_locals ls(dec_clock s))b YlmA.
Proof.
intros M P O ->Fit Len L;destruct(entry_facts _ _ _ _ _ _ _ _ transaction_decl L)as(-> &Els&_);split;[reflexivity|].
assert(H:has_heap s)by(exists(w2n hp),hp;split;[exact(proj1 P)|split;[lia|exact(proj1(proj2 O))]]).
lazymatch goal with|-Ylkb _ _ ?st _ _=>set(en:=st)end.
assert(Pe:Ya en(strlit "p")src)by(unfold en,Ya;rewrite Els;reflexivity).
assert(Le:Ya en(strlit "len")n)by(unfold en,Ya;rewrite Els;reflexivity).
assert(Me:mapped en)by exact M;assert(He:has_heap en)by exact H;assert(Ae:YaH en hp fp sp)by exact P.
clearbody en;apply Ylkd;unfold Yh,guestFn_decode_transaction;cbn[body].
refine(Y3O _ _ _ _ _ _(Ylkh _ _ _ _ _ _ _ en _ Me He)_);[|shelve].
intros v0 V0;cbn[eval]in V0;injection V0 as<-.
apply Ylkh;[|exact Me|exact He];intros v1 V1;cbn[eval]in V1;injection V1 as<-.
apply seq_here;[| |exact Me|exact He].
- apply Ylm9 with(a:=Ylm1);[|exact Me|exact He].
intros vs b ls0 rt0 A L0;cbn[extra.OPT_MMAP eval set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A;cbn in A;unfold Ya in Pe,Le;rewrite Pe,Le in A;injection A as<-.
change(lookup_code(code en)(strlit "decode_transaction_rlp")[ValWord src;ValWord n]=Some(b,(ls0,rt0)))in L0;rewrite(proj1 Me)in L0.
destruct(entry_facts _ _ _ _ _ _ _ _ transaction_rlp_decl L0)as(-> &E0&_);apply Ylkd.
lazymatch goal with|-YRE _ _ ?st _ _=>refine(Ylm8 src n hp fp sp st Me He _ Ae O _ _ Fit Len)end.
+unfold YsZ;cbn[set_locals locals];rewrite E0;exact(YcM2 small _(strlit "len")_(YcM2 small _(strlit "p")_(YcM1 small)eq_refl)eq_refl).
+unfold Ya;cbn[set_locals locals];rewrite E0;reflexivity.
+unfold Ya;cbn[set_locals locals];rewrite E0;reflexivity.
- intros u _ Mu Hu;lazymatch goal with|-YRE _ _ _ ?p _=>exact(leaf_here YD8 Yzd p u eq_refl eq_refl Mu Hu)end.
Unshelve. vm_compute;discriminate.
Qed.
Definition YlmC:=match versioned_round with DecCall _ _ _ l _=>l|_=>[]end.
Definition YlmD:=match versioned_round with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YlmE:versioned_round=DecCall(strlit "tx")One(strlit "decode_transaction")YlmC YlmD.
Proof. vm_compute;reflexivity. Qed.
Definition tail_flat:N:=Eval vm_compute in known(loop_quote 0[]scan_known YlmD).
Lemma tail_quote:loop_quote 0[]scan_known YlmD=Some tail_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_once(s:state 64 F):mapped s ->has_heap s ->once s YlmD tail_flat.
Proof.
intros M H;apply Ylke;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W.
assert(Q:YbF 0 YlmD s Yl9r scan_known).
{ apply Ys1;[vm_compute;reflexivity|];apply YdP;pose proof(Yl9z F)as K;change scan_price with scan_known in K;exact K. }
pose proof(loop_quote_ok YlmD s 0[]scan_known YlmD tail_flat Yl9r(no_rate _ _ _) (or_introl eq_refl)Q tail_quote)as P.
pose proof(YkUo _ _ _ _ _ P s r t k(reached_root _ _)M H E Nt W);lia.
Qed.
Definition YlmF arr n pl(s:state 64 F):=exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp/\w2n arr+16*n<=w2n hp/\w2n pl<=w2n hp/\ Ycha s arr n pl/\Ya s(strlit "txs")arr/\Ya s(strlit "ntx")(n2w n) /\ exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma YlmG(s:state 64 F)arr n j pl vs:Ya s(strlit "txs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->Ycha s arr n pl ->extra.OPT_MMAP(eval s)YlmC=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n YG<=w2n p/\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&Lo&Range);unfold Ya in Arr,I.
set(a1:=(Op asm.Add[Var Local(strlit "txs");Panop panLang.Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]:panLang.exp 64)).
set(a2:=(Op asm.Add[Var Local(strlit "txs");Panop panLang.Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:panLang.exp 64)).
assert(Pa:eval s a1=Some(ValWord(arr+n2w(16*j))%w)).
{ cbn[a1 eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w(16*j))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s a2=Some(ValWord(Ypl arr j))).
{ cbn[a2 eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Ypl arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Ypl;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One a1;panLang.Load One a2]=Some vs)in Args;clearbody a1 a2.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One a1))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One a2))as[b|]eqn:B;[|discriminate].
pose proof(Ycfo s _ _ _ _ Pa P A)as ->;pose proof(Ycfo s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
Definition round_flat:N:=Eval vm_compute in 100+(YlmA+tail_flat).
Lemma YlmH(s:state 64 F)j n v:n<1073741824 ->Ya s(strlit "ntx")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->j<n.
Proof.
intros Bn N0 I Le G Nz.
assert(Sm:forall x,x<=n ->w2n(n2w x:word 64)=x)by(intros x X;change(w2n(n2w x:word 64))with(x mod dimword 64);change(dimword 64)with 18446744073709551616;apply N.mod_small;lia).
pose proof(Ybri s _ _ _ _ v I N0 ltac:(rewrite Sm by lia;change(INT_MIN 64)with 9223372036854775808;lia)ltac:(rewrite Sm by lia;change(INT_MIN 64)with 9223372036854775808;lia)G Nz)as Lt.
rewrite !Sm in Lt by lia;exact Lt.
Qed.
Lemma YlmI(hp fp sp pl p len:word 64):YbA hp fp sp ->w2n pl<=w2n hp ->w2n YG<=w2n p ->w2n p+w2n len+8<=w2n pl ->w2n p+w2n len<=w2n hp/\w2n len<=YJ9.
Proof. intros O A B C;pose proof(proj1(proj2 O))as Hi;change(w2n hp<=2952790016)in Hi;change(2701132496<=w2n p)in B;unfold YJ9;lia. Qed.
Lemma YlmJ arr n pl(s:state 64 F)v:n<1073741824 ->YlmF arr n pl s ->mapped s ->has_heap s ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->once(dec_clock s)versioned_round round_flat.
Proof.
intros Bn(hp&fp&sp&P&O&Ea&Ep&Rows&Tx&Nx&j&Le&I)M H G Nz;pose proof(YlmH s j n v Bn Nx I Le G Nz)as J;rewrite YlmE.
refine(Y3O _ _ _ _ _ _(Ylki YD8 Yzd _ _ _ _ _ YlmA tail_flat(dec_clock s)_ _ M H)_);[| |vm_compute;discriminate].
- intros vs b ls rt A L;destruct(YlmG(dec_clock s)arr n j pl vs Tx I J Rows A)as(p&len& -> &Lo&R).
destruct(YlmI _ _ _ _ _ _ O Ep Lo R)as(Fit&Len);change(code(dec_clock s))with(code s)in L;rewrite(proj1 M)in L.
exact(proj2(YlmB p len hp fp sp _ b ls rt(dec_clock s)M P O eq_refl Fit Len L)).
- intros vs b ls rt w z _ _ _ Mz Hz;apply tail_once;[exact Mz|exact Hz].
Qed.
Lemma YlmK arr n pl(s:state 64 F)v r u:n<1073741824 ->YlmF arr n pl s ->mapped s ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->evaluate(versioned_round,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->YlmF arr n pl u.
Proof.
intros Bn(hp&fp&sp&P&O&Ea&Ep&Rows&Tx&Nx&j&Le&I)M G Nz E R;pose proof(YlmH s j n v Bn Nx I Le G Nz)as J.
assert(Iu:Ya u(strlit "i")(n2w(j+1))).
{ pose proof(YhZ(strlit "i")versioned_round 1 ltac:(vm_compute;reflexivity)(dec_clock s)(n2w j)I)as St;rewrite E in St;rewrite word_add_n2w in St;destruct R as[->| ->];cbn[Yvs]in St;first[exact St|contradiction|discriminate St|idtac "ST"]. }
assert(Ms:mapped(dec_clock s))by exact M;change(YaH(dec_clock s)hp fp sp)in P;change(Ycha(dec_clock s)arr n pl)in Rows.
change(Ya(dec_clock s)(strlit "txs")arr)in Tx;change(Ya(dec_clock s)(strlit "ntx")(n2w n))in Nx;clear I Le G M;revert P Rows Tx Nx E Ms;generalize(dec_clock s);clear s;intros s P Rows Tx Nx E M.
assert(Tu:Ya u(strlit "txs")arr)by(unfold Ya;rewrite(Ybf(strlit "txs")versioned_round ltac:(vm_compute;reflexivity)_ _ _ E ltac:(destruct R as[->| ->];exact Logic.I));exact Tx).
assert(Nu:Ya u(strlit "ntx")(n2w n))by(unfold Ya;rewrite(Ybf(strlit "ntx")versioned_round ltac:(vm_compute;reflexivity)_ _ _ E ltac:(destruct R as[->| ->];exact Logic.I));exact Nx).
rewrite YlmE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|destruct R as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct R as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct R as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[q|]z]eqn:B;[destruct q|];try solve[destruct R as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct R as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>set(first:=st)in E;destruct(evaluate(q,first))as[r1 last]eqn:Body end.
injection E as -> <-.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)transaction_decl L)as ->.
pose proof(YI _(set_locals ls(dec_clock s))_ _ B M)as Mz.
destruct(Yhmf(set_locals ls(dec_clock s))z arr n pl hp fp sp _ M P O Ea Rows B)as(Rz&next&Pz&Oz&Grow).
pose proof(Ygj Ycpv Ycpw YlmD ltac:(vm_compute;reflexivity)first last r(proj1 Mz)Body)as Same.
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory last=memory z)in Mem;change(globals last=globals z)in Gl.
exists next,fp,sp;split;[unfold YaH;change(globals(set_locals _ last))with(globals last);rewrite Gl;exact Pz|split;[exact Oz|split;[lia|split;[lia|split;[|split;[exact Tu|split;[exact Nu|exists(j+1);split;[lia|exact Iu]]]]]]]].
unfold Ycha;change(memory(set_locals _ last))with(memory last);rewrite Mem;exact Rz.
Qed.
Definition YlmL:N:=Eval vm_compute in(YF(While versioned_test versioned_round)+round_flat)/400+1.
Definition loop_flat:N:=Eval vm_compute in 2*YF(While versioned_test versioned_round)+round_flat.
Definition scan_rate:N:=Eval vm_compute in YD8+YlmL.
Theorem YlmM arr n pl(s:state 64 F):n<1073741824 ->YlmF arr n pl s ->mapped s ->has_heap s ->YRE scan_rate Yzd s(While versioned_test versioned_round)loop_flat.
Proof.
intros Bn Sp M H;assert(Fl:floor_ok versioned_round=true)by(vm_compute;reflexivity).
pose proof(Ylkf YD8 Yzd YlmL 400 versioned_test versioned_round round_flat(YlmF arr n pl)Fl ltac:(lia)ltac:(vm_compute;discriminate))as K.
change scan_rate with(YD8+YlmL);change loop_flat with(2*YF(While versioned_test versioned_round)+round_flat).
intros r t k E Nt W;refine(K _ _ s Sp M H r t k E Nt W).
- intros x v Sx Mx Hx G Nz;exact(YlmJ arr n pl x v Bn Sx Mx Hx G Nz).
- intros x v r0 u Sx Mx Hx G Nz E0 R;split;[|exact(YlmK arr n pl x v r0 u Bn Sx Mx G Nz E0 R)].
destruct(YeC versioned_round(dec_clock x)u r0 Fl Mx Hx E0 ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room x u Hx Hu(Ykz0(dec_clock x)u r0 R(proj1 Mx)E0)).
Qed.
Lemma field_load(s:state 64 F)x(a w e:word 64)v:Ya s x a ->memory s(a+e)%w=Word w ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const e]))=Some v ->v=ValWord w.
Proof.
intros X M E;refine(Ycfo s _ _ _ _ _ M E);cbn[eval extra.OPT_MMAP];unfold Ya in X;rewrite X;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YlmN:=match YAk with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))))))=>q|_=>panLang.Skip end.
Definition YlmO:N:=Eval vm_compute in 200+loop_flat.
Theorem YlmP si pl hdr hp fp sp(s:state 64 F):mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n hdr<=w2n hp ->Ya s(strlit "si")si ->memory s si=Word pl ->YLp s pl hdr ->YRE scan_rate Yzd s YAk YlmO.
Proof.
intros M P O Low Si Obj(Room&arr&n&Arr&Num&Bn&_&Size&Rows).
assert(H:has_heap s)by(exists(w2n hp),hp;split;[exact(proj1 P)|split;[lia|exact(proj1(proj2 O))]]).
assert(Obj0:memory s(si+n2w 0)%w=Word pl)by(rewrite(proj1 WORD_ADD_0);exact Obj).
unfold YAk,Yh,guestFn_is_valid_versioned_hashes;cbn[body].
refine(Y3O _ _ _ _ _ _(Ylkh _ _ _ _ _ _ _ s _ M H)_);[|shelve];intros v1 V1;pose proof(field_load s _ _ _ _ _ Si Obj0 V1)as ->;clear V1.
apply Ylkh;[|exact M|exact H];intros v2 V2.
lazymatch type of V2 with eval ?st _=_=>pose proof(field_load st(strlit "pl")pl arr(n2w 32)v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Arr V2)as ->end;clear V2.
apply Ylkh;[|exact M|exact H];intros v3 V3.
lazymatch type of V3 with eval ?st _=_=>pose proof(field_load st(strlit "pl")pl(n2w n)(n2w 40)v3 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Num V3)as ->end;clear V3.
apply Ylkh;[|exact M|exact H];intros v4 _.
apply Ylkh;[|exact M|exact H];intros v5 _.
apply Ylkh;[|exact M|exact H];intros v6 _.
apply Ylkh;[|exact M|exact H];intros v7 V7;cbn[eval]in V7;injection V7 as<-.
apply seq_here;[| |exact M|exact H].
- lazymatch goal with|-YRE _ _ ?st _ _=>refine(YlmM arr n pl st Bn _ M H)end.
exists hp,fp,sp;split;[exact P|split;[exact O|split;[lia|split;[lia|split;[exact Rows|]]]]].
split;[|split;[|exists 0;split;[lia|]]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros u _ Mu Hu;exact(walk_ok scan_rate Yzd fields(YllB scan_rate)YlmN _ u ltac:(vm_compute;reflexivity)Mu Hu).
Unshelve. vm_compute;discriminate.
Qed.
End Rounds.
End Qdvw.
Module Qdvx.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6.
Import Qa0a QaA QbY Qe3 QaR QdW QdZV QdZq QdZs Qdtp Qdtq QdrQ Qdvj.
Import FrameIterationWork(YQv).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW4 Qdqq Qdtr.
Import Qdvo QDW Qdtp Qdvs Qro QaP Qdvr Q1B QaN Qa4y Qdtt Qwz QiQ QdW5 QcL Qdvm Qdvw Qb1r Q8I QKn QJ Qgr QcO Qdq.
Import QdWR QcH Qaw QcO Qb6 Qai QcL Qdvm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YlmQ(p:prog 64):bool:=Qdto.hashes_mark p.
Example versioned_once:YcEO YlmQ(strlit "is_valid_versioned_hashes")Yr3/\YlmQ YAk=true.
Proof. Local Transparent Yi guestAst. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Example vvh_shape:Yr3=DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes")[Var Local(strlit "si")]Ycq1.
Proof. vm_compute;reflexivity. Qed.
Lemma YlmR:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(YAk,One)).
Proof. Local Transparent Yi guestAst. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YlmS input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->mapped start ->reached QG.entry_call start YAk u ->YRE scan_rate Yzd u YAk YlmO.
Proof.
intros D start Un Sv M At;destruct versioned_once as(Once&Mk).
destruct(YcEP _ _ _ _ start u Once Mk(proj1 M)At)as(b&args&ls&rt&Rb&Call& (vs&Args&Look&_) & ->).
rewrite vvh_shape in Call;destruct Call as(_&Eargs);subst args.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
destruct(YehH input ctxt s0 k b 0 D Un Sv(N.le_0_l _)Rb)as((hp&fp&sp&Ptr&Order) &si&pl&hdr&_&Si&_&_&Obj& (floor&Hp&Low&_) &Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Si;rewrite Si in Args;injection Args as<-.
rewrite(proj1 Mb)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ YlmR Look)as(_&Els&_).
refine(YlmP si pl hdr hp fp sp(set_locals ls(dec_clock b))Mb Ptr Order Low _ Obj Rows).
unfold Ya;cbn[set_locals locals];rewrite Els;reflexivity.
Qed.
  Definition YlmT:N:=Eval vm_compute in YlmO+Yzd.
Theorem YlmU input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->mapped start ->reached QG.entry_call start YAk u ->Yeh scan_rate u YAk YlmT.
Proof.
intros D start Un Sv M At r t j E Nt W;destruct(YlmS input ctxt s0 k u D Un Sv M At r t j E Nt W)as(Le&G);split;[|exact G].
assert(spare Yzd r<=Yzd)by(destruct r as[[]|];cbn[spare];lia);change YlmT with(YlmO+Yzd);lia.
Qed.
Definition length_price:N:=Eval vm_compute in YlmO+Yzd+scan_rate*251658241.
Theorem YlmV:Yjq YAk length_price.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YcE)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdto.hashes_heap _ u M B U P At)as[Heap Cap].
destruct(YlmS input ctxt s0 k u D U P M At r z j E Nt W)as(Le&_).
pose proof(N.mul_le_mono_l _ _ scan_rate Cap);assert(spare Yzd r<=Yzd)by(destruct r as[[]|];cbn[spare];lia).
change length_price with(YlmO+Yzd+scan_rate*251658241);lia.
Qed.
End Qdvx.
Module Qdvy.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO.
Import ast.
Import Qae QagP Qcm QaP QagQ QagR Qph QagS Qagt.
Import Qagu QcrE QcrG Qcr7 QcrD QcrA.
Import QcrH Qcr6 Qcr5.
Import QdOy QdP QdOz Qlf Qap QaA.
Local Abbreviation row:=QagS.bloom_log_row.
Local Abbreviation rows:=QagS.bloom_rows.
Import QdP0 Qyf Qb5 QsF QB1 QdJB QdK3 QdW QdSk QdSq QdP1.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:YM7 s hp out st pad front ->Ya s(strlit "logs")logs ->Yl34 s logs(YrL front out) ->Ylc s logs<=31457280 ->Qb5.Ybr s(Yh guestFn_logs_bloom)41000000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=41000000000000000000000-2000000).
assert(Q:Qb5.Ybr s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply YyC;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Yl34 u logs(YrL front out)).
{ refine(Yl35 s u _ _ Data _);intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:Ylc u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ylc,Qbv.Y8 in Count|-*;rewrite Q;exact Count. }
apply YTJ;intros n Nv p Pv i[= <-].
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh u _ _(n2w 8)Lu)(Qbv.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh d _ _(n2w 0)Ld)(Qbv.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yl0 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yl0 u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(Ylc u logs)(Ylc u logs)).
{ assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ylc;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(YyC rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YF rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdvy.
Module Qdvz.
Import Q3w Qab.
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
Import Qat QT QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QaY Qah Qaw.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq Qat QG Qae QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT QU Qan QKZ QaY QQ QJ Qab Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import QT QU Qan Qah QQ QbO Qac QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha Qad QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import Qat QfA QT QU Qan QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qan Quo Qma QqC QQ QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QbV QaJ QkH.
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
Import QG QN QQ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ QbV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QbV QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq Qat QG Qa7 Qae QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac Qaw Qah QaJ Qdz QbX QqP Qma Qvt QCW Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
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
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import Qan QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU.
Import Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ Qad Qah QaT QG Qaw QU Qax Qac QaX QeS QdT QeO Qab Qdz QaJ QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QaY QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7.
Import QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import Qafa Qss Qb6.
Import QdSh QdSi Qc4.
Import QEb.
Import Qgp QaR Qcw Qao Qbr QaX.
Import Qqm QU Qab.
Import QaMx Qaw QcH Qa5.
Import QfP QaI Qer Qa3 QQ QG QT QN QJ Qah Qg1 Qb6 Qmo Qb2.
Import QC5 QahF Qafa.
Import QcN QcO QzR Qfe Qgr IRBackCapBuilderShift QaJ SiteTracker Qahk QagT QdSj.
Import QcrH Qcr6 Qcr5 QdOy QdSk QdSr QdSw QdSx QaA Qap.
Local Opaque evaluate Yi guestAst source_work.
  Import Qdvy.
Definition bloom_price:N:=41000000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YCI(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YCI p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
  Definition at_call(s:S)(p:prog 64)(u:S):=(p=YvU/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YF YvU+bloom_price.
Lemma call_quote:Qbe.normal_quote_using(fun _ _=>None)bloom_only YvU=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S): (forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qb5.Ybr s YvU bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YCI _(fun _ _=>None)bloom_only _ YvU bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold YvU,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps YvU sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YCI p))(Qch.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Yl2k t raw safe ->Yl34 t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
  Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start Yxh e ->reached QG.entry_call start YvU s ->Yn e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->Yl2i e bo raw data m cap ->lreach Yxh e YvU s ->Qb5.Ybr s YvU bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdST start s YvU M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QeN.Yl2 _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn e p)in Hp;unfold Yn in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(QeN.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(QeN.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qch.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yac he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h&_&X&_);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs&Vals&Look&_).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as<-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qb5.Ybr ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yn entry(Yac he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yac he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YM7 entry(Yac he(n2w 256))he Yc2 Yc1 YG).
{ unfold YM7;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl2l e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yy)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YgB d s0 k ->Yl2m(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjq YvU bloom_call_price.
Proof.
intros Two Exits;refine(YkjK d _ _ _).
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YkKl(Yae _ _ YeR Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdXj input ctxt s0 k D Sites Entries)as Inputs.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl33 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkjL d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Rest))as Z;lia. }
destruct(Yl2z input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl3K input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl3N start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End Qdvz.
Module Qdw0.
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
Import QT QN QU Qub QQ QME QJz QaZ QaY QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import QPv.
Import Qp5.
Definition chunks(x:N):=(heapEnd-x+63)/64.
Lemma YlmW x:x<heapEnd ->chunks(x+64)<chunks x.
Proof.
intros L;unfold chunks;pose proof(N.div_mod(heapEnd-x+63)64 ltac:(lia));pose proof(N.mod_lt(heapEnd-x+63)64 ltac:(lia)).
pose proof(N.div_mod(heapEnd-(x+64)+63)64 ltac:(lia));lia.
Qed.
Definition YlmX {F} (s:state 64 F) :=match eval s YGq with Some(Val(Word w))=>chunks(w2n w) |_=>0 end.
Local Opaque Yi evaluate.
Lemma YlmY {F} (s t:state 64 F) :mapped s ->evaluate(YXg,s)=(None,t) ->YlmX t<YlmX s.
Proof.
intros M E;pose proof E as Run;unfold YXg in E;destruct(Ya1 _ _ _ _ E)as(u&C&S).
destruct(YyN _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YGq)as[actual|]eqn:ptr;try discriminate args.
cbn[YGq local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B, (FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(Ya5z s "p" base idx B I)as A.
pose proof(YaD2 s u _ YGq _ M A C)as Valid.
pose proof(YpR(strlit "p")YXg 0 eq_refl s base B)as K.
pose proof(YpR(strlit "i")YXg 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold YlmX,YGq;rewrite A,(Ya5z _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YJv in Valid;unfold word_add at 1;rewrite w2n_n2w;change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small; [apply YlmW;lia|change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdw0.
Module Qdw1.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ Qbu QdW QhL QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qdw0 Qyh QdJD QaZ QJz.
  Definition sha_loop_guard:exp 64:=match Y6r with Seq _(Dec _ _ _(Seq(While g _)_))=>g|_=>Const(n2w 0)end.
Lemma sha_shape:Y6r=Seq(match Y6r with Seq a _=>a|_=>panLang.Skip end) (Dec(strlit "i")One(Const(n2w 0)) (Seq(While sha_loop_guard YXg) (match Y6r with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end))).
Proof. reflexivity. Qed.
Definition sha_loop_work:N:=4290000000000.
Lemma YlmZ F:@Yb9 F YF YXg 8100.
Proof.
intros s r t k M E G W;refine(N.le_trans _ _ _(YeF _(sharp_sound F)YXg 8078 _ s r t k M E G W)_);vm_compute;first[reflexivity|discriminate].
Qed.
Lemma sha_loop_fine F:@Yb9 F YF(While sha_loop_guard YXg)sha_loop_work.
Proof.
intros s r t k M E Ok W.
set(inv:=fun(st:state 64 F)n=>mapped st/\ n=1+YlmX st).
eapply N.le_trans.
- eapply(YnU YF sha_loop_guard YXg inv 8100);[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st n v ret u[T ->]guard nz pos Run Good;split.
+intros j;exact(YlmZ F(dec_clock st)ret u j T Run Good).
+destruct ret as[ex|];[destruct ex|];try lia.
*exfalso;exact(Ya3z YXg eq_refl _ _ Run).
*exists(1+YlmX u);split;[|split;[exact(YI _ _ _ _ Run T)|reflexivity]].
apply N.add_lt_mono_l;exact(YlmY(dec_clock st)u T Run).
- assert(Cap:YlmX s<=chunks 0)by(unfold YlmX;destruct(eval s YGq)as[[[w]| | ]|];try lia;unfold chunks;apply N.Div0.div_le_mono;lia).
apply N.le_trans with(m:=YF(While sha_loop_guard YXg)+(YF(While sha_loop_guard YXg)+8100)*(1+chunks 0));[apply N.add_le_mono_l,N.mul_le_mono_l;lia|vm_compute;discriminate].
Qed.
Definition sha_env(f:mlstring):=if bool_decide(f=strlit "sha256_finish")then Some 417 else YkZx f.
Lemma sha_env_sound F:@Ydp F sha_env.
Proof.
intros f args p sh n D;unfold sha_env;destruct(bool_decide _)eqn:B;[|exact(sharp_sound F f args p sh n D)].
apply bool_decide_spec in B;subst f;intros[= <-];exact(QdJD.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition sha_quote:=normal_quote_using(fun _ _=>Some sha_loop_work)sha_env Y6r.
Definition sha_price:N:=Eval vm_compute in match sha_quote with Some k=>k|None=>0 end.
Print sha_price.
Example sha_quote_checked:sha_quote=Some sha_price.
Proof. vm_compute;reflexivity. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem sha_work F:@Yb9 F YF Y6r sha_price.
Proof.
refine(@YBz F(fun _ _=>Some sha_loop_work)sha_env(sha_env_sound F)Y6r sha_price _ sha_quote_checked).
rewrite sha_shape;cbn[loop_obligations].
split;[vm_compute;repeat split|split;[|vm_compute;repeat split]].
intros extra H;apply some_value in H;subst extra;intros s r t k M E Nt W;pose proof(sha_loop_fine F s r t k M E Nt W);lia.
Qed.
Local Transparent Yi guestAst.
Lemma sha_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Y6r,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition requests_table:specs:=[(strlit "heap_mark",Yfq 2);(strlit "heap_release",Yfq 5);(strlit "alloc",Yfq 84);(strlit "sha256",Yfq sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQI);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(YuY F _ _ _ _ _ sha_decl(sha_work F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y5r _ _ In)as Top;unfold Yhb in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YhvR p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Yb9 F YF(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(YqD F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Ye0(slice_state z y o c m b)) | |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>apply(Ye0(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y5r _ _ In)as Top;unfold Yhb in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
End Qdw1.
Module Qdw2.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq Qbe QbQ QdJD QbX Qsl QJ QtU Qjf QcO Qgr QdJE QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qah QdPj QmH QG QaV QdSa QdSi QdSj Qdvz.
  Definition bloom_marks(p:prog 64):option N:=if YCI p then Some bloom_call_price else None.
Section Marked.
Variable marks:prog 64->option N.
Variable symbolic:exp 64->prog 64->option open_cost.
Fixpoint marked_open(env:mlstring->option open_cost)(p:prog 64):option open_cost:=match marks p with Some n=>Some(Y4u n)|None=>YamF(YF p)(match p with|Dec _ _ _ q=>marked_open env q|Seq a b=>YamE(marked_open env a)(marked_open env b) |If _ a b=>YamD YamC(marked_open env a)(marked_open env b) |DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YamE(env f)(marked_open env q) |panLang.Call _ f _=>env f|While g b=>symbolic g b|_=>Some(Y4u 0)end)end.
Theorem marked_correct loops prices env callee:(forall g b,YVH prices(symbolic g b)(loops g b)) ->(forall f,YVH prices(env f)(callee f)) ->forall p,YVH prices(marked_open env p)(region_quote marks loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;cbn[marked_open region_quote];(destruct(marks _)as[n|];[exact(YamG prices(Some n))|]);apply YamH;try solve[exact(YamG prices(Some 0))|apply Loops|apply IH|apply YamJ;apply IH|apply YamK;apply IH|apply YamJ;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply YamJ;[apply Calls|apply IH].
Qed.
End Marked.
Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qdw1.requests_hash_price else QdPj.block_known f.
Lemma block_known_sound F:@Ydp F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdPj.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdJE.requests_decl in D;injection D as _<- _;exact(Qdw1.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))YanL then Some(0,[f])else option_map Y4u(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanL then Some(cost f)else block_known f.
Definition log_block_price:N:=Eval vm_compute in match marked_open bloom_marks(fun _ _=>Some(0,[YanM]))known_symbol Yi5 with Some(n,_)=>n|None=>0 end.
Print log_block_price.
Lemma log_structure:marked_open bloom_marks(fun _ _=>Some(0,[YanM]))known_symbol Yi5=Some(log_block_price,YanN).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma marked_regions_hold {F}(valid:prog 64->state 64 F->Prop)marks:(forall q n,marks q=Some n ->YCN valid q n) ->forall p,region_checks valid marks p.
Proof.
intro H;fix IH 1;intro p;destruct p;cbn[region_checks];(destruct(marks _)as[n|]eqn:E;[exact(H _ _ E)|]);try exact I;try solve[apply IH|split;apply IH].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Lemma loops_checks {F}root(start:state 64 F)loop:forall p,reached_loops root start loop p ->context_checks(reached root start)(fun _=>true)loop p.
Proof.
fix IH 1;intros p;destruct p;cbn[reached_loops context_checks];intro H;split;try reflexivity;try solve[exact H|apply IH,H|destruct H as[L R];split;apply IH;assumption].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH,H.
Qed.
Local Opaque block_known log_block_price bloom_call_price.
Theorem log_calculation cost:region_quote bloom_marks(fun _ _=>Some(cost YanM))(known_env cost)Yi5=Some(open_value cost(log_block_price,YanN)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ log_structure).
- intros;apply named_quote.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply YamG].
Qed.
Theorem log_block_work(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in mapped start ->Yb0 root start YvU bloom_call_price ->YanW root start cost ->Yb0 root start Yen(4+cost YanM) ->Yb0 root start Yi5(open_value cost(log_block_price,YanN)).
Proof.
intros root M Bloom Calls Loop.
refine(Y4f bloom_marks(fun _ _=>Some(cost YanM))(known_env cost)(reached root start)(fun _=>true)_ _ Yi5 _ _ _(log_calculation cost)).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanL)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(YdP root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCI q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yc3 YCI _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeI YCI QG.entry_call))in In;rewrite Yl30 in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks;unfold Yi5,Yh;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply some_value' in H;subst extra;exact Loop.
Qed.
Import QcO Qsl.
Theorem log_block_phase_late d:2<=d ->covered_exit_facts_late d ->phase_ok Block log_block_price.
Proof.
intros Two Exits;refine(Ybn _ _ _(Yae _ _ Ygi(covered_bloom_call_late d Two Exits))).
intros input ctxt s0 k(D&Bloom);cbv zeta;intros cost Calls Loop.
unfold start_setup in D.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(log_block_work _ cost M Bloom Calls Loop).
Qed.
Theorem log_block_closed:phase_ok Block log_block_price.
Proof. exact(log_block_phase_late 17 ltac:(lia) (QdTL.covered_exit_facts_hold Qdq.YcE Qfe.YeR)). Qed.
End Qdw2.
Module Qdw3.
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
Import QaR Qe3 QaA QbY Qap QT QN QQ Qbu.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Definition tx_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd]in snd(List.nth 0(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition wd_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd Datatypes.app]in snd(List.nth 1(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition Ylma {F}(s:state 64 F) (e:exp 64):N:=match eval s e with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Lemma Ylmb {F}(s t:state 64 F)e w d:eval s e=Some(ValWord w)->eval t e=Some(ValWord(w+n2w d)%w)->w2n w<heapEnd->0<d<=64->Ylma t e<Ylma s e.
Proof.
intros A B H D;unfold Ylma;rewrite A,B;cbn[ValWord].
unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616.
assert(heapEnd<1099511627776)by(vm_compute;reflexivity).
rewrite(N.mod_small d)by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem Ylmc {F} g b e n: @Yb9 F YF b n-> (forall(s t:state 64 F)r,mapped s->evaluate(b,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylma t e<Ylma s e)-> @Yb9 F YF(While g b) (YF(While g b)+(YF(While g b)+n)*(1+heapEnd)).
Proof.
intros Fee Step s r t k M E Nt W.
set(inv:=fun(u:state 64 F)j=>mapped u/\ j=1+Ylma u e).
eapply N.le_trans.
- refine(YnU YF g b inv n _ _ s r t(conj M eq_refl)E Nt k W).
intros u l v o z(Map& ->)G Nz Cl B Good;split.
+exact(fun j=>Fee(dec_clock u)o z j Map B Good).
+assert(Q:o=None \/o=Some panSem.Continue ->exists m,m<1+Ylma u e/\ inv z m).
{ intro Active;exists(1+Ylma z e);split;[|exact(conj(YI _ _ _ _ B Map)eq_refl)].
pose proof(Step(dec_clock u)z o Map B Active)as D;unfold Ylma,dec_clock in D;rewrite eval_set_clock in D;apply N.add_lt_mono_l;exact D. }
destruct o as[o|];[destruct o;try lia|];apply Q;auto.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold Ylma;destruct(eval s e)as[[[w]|fs|nm fs]|];lia.
Qed.
Print tx_row. Print wd_row.
End Qdw3.
Module Qdw4.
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
Import QaR Qe3 QaA QbY QT QN QQ.
Import Parameters.
Import QhI QO9 QdB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3.
Definition Ylmd(fn:decl 64):=snd(List.nth 0(Qdw3.loops(Yh fn)) (Const(n2w 0),Skip)).
Definition Ylme:=Ylmd guestFn_ssz_check_offsets.
Definition split_row:=Ylmd guestFn_ssz_split_var_list.
Definition Ylmf:=Ylmd guestFn_decode_bytes_list.
Definition Ylmg:=Ylmd guestFn_decode_requests.
Definition Ylmh:=Ylmd guestFn_decode_stateless_input.
Definition reading {F}(p:prog 64)byte a:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->exists v,eval s(Ya7K byte a)=Some v.
Lemma Ylmi F x sh a es tail: @reading F(Dec x sh(Op Or(LoadByte a::es))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma Ylmj F dst a es tail: @reading F(Seq(Store dst(Op Or(LoadByte a::es)))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s dst)as[[[w]|fs|nm fs]|];try solve[intros E[->| ->];discriminate].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma Ylmk {F} p base d byte: @reading F p byte(indexed_address base(strlit "i")d)->nested_stride base p=Some 0->nested_stride(strlit "i")p=Some 1->0<d<=64->forall(s t:state 64 F)r,mapped s->evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylma t(indexed_address base(strlit "i")d)<Ylma s(indexed_address base(strlit "i")d).
Proof.
intros Read Base Step D s t r M E A.
destruct(Read s t r E A)as(v&V).
destruct(Ya7L _ _ s _(proj2 M)V)as(w&W&_&H).
refine(Ylmb s t _ _ d W _ H D).
destruct(Ya7J _ _ _ _ _ W)as(b&i&B&I&J);injection J as ->.
pose proof(YhZ _ _ _ Base s b B)as B'.
pose proof(YhZ _ _ _ Step s i I)as I'.
rewrite E in B',I';destruct A as[->| ->];[|contradiction].
rewrite(proj1 WORD_ADD_0)in B';rewrite(Yvc _ _ _ _ _ d B' I'),Ya9i,N.mul_1_l;reflexivity.
Qed.
Lemma Ylml F:@reading F Ylme false(indexed_address(strlit "offs")(strlit "i")8).
Proof. intros s t r;apply Ya9h;reflexivity. Qed.
Lemma Ylmm F:@reading F split_row true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold split_row,Ylmd;cbn[Yh body guestFn_ssz_split_var_list loops List.nth snd app];apply Ylmi. Qed.
Lemma Ylmn F:@reading F Ylmg true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold Ylmg,Ylmd;cbn[Yh body guestFn_decode_requests loops List.nth snd app];apply Ylmj. Qed.
Lemma Ylmo F:@reading F Ylmh true(indexed_address(strlit "wp")(strlit "i")4).
Proof. unfold Ylmh,Ylmd;cbn[Yh body guestFn_decode_stateless_input loops List.nth snd app];apply Ylmj. Qed.
End Qdw4.
Module Qdw5.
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
Import QaR Qe3 QU QaA QbY QT QN QQ.
Import Parameters.
Import QhI QdB.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3.
Import Qdw4 QaO.
Definition Ylmp:exp 64:=RField 0(Var Local(strlit "r")).
Definition Ylmq:exp 64:=Op Add[Ylmp;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma Ylmr F x a yes no tail: @reading F(Seq(If(Cmp Lower x(panLang.Load One a))yes no)tail)false a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp _ _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(panLang.Load One a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval]in V,Z;rewrite Z in V;destruct(eval s x)as[[[w]|fs|nm fs]|];discriminate.
Qed.
Lemma Ylms F:@reading F Ylmf false Ylmq.
Proof. unfold Ylmf,Ylmd;cbn[Yh body guestFn_decode_bytes_list loops List.nth snd app];apply Ylmr. Qed.
Definition addr e:exp 64:=Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma Ylmt {F} (s t:state 64 F)e w:eval s(addr e)=Some(ValWord w)->eval t e=eval s e->evaluate(Ylmf,s)=(None,t)->eval t(addr e)=Some(ValWord(w+n2w 16)%w).
Proof.
intros A B E;unfold addr in*;cbn[eval extra.OPT_MMAP]in A|-*;rewrite B.
destruct(eval s e)as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhZ(strlit "i")Ylmf 1 eq_refl s i I)as I'.
rewrite E in I';unfold Ya in I';rewrite I';injection A as<-.
change(Some(ValWord(p+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
Qed.
Import QdM.
Lemma Ylmu {F}(s t:state 64 F)r:mapped s->evaluate(Ylmf,s)=(r,t)->(r=None \/r=Some panSem.Continue)->Ylma t Ylmq<Ylma s Ylmq.
Proof.
intros M E Active;destruct(Ylms F s t r E Active)as(v&V).
destruct(Ya7L _ _ s _(proj2 M)V)as(w&A&_&H).
refine(Ylmb s t Ylmq w 16 A _ H ltac:(lia)).
pose proof(YfQ Ylmf eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
refine(Ylmt s t Ylmp w A _ E).
pose proof(Ybf(strlit "r")Ylmf eq_refl s t None E I)as R.
unfold Ylmp;cbn[eval];rewrite R;reflexivity.
Qed.
End Qdw5.
Module Qdw6.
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
Import QaR Qe3 QaA QbY QT QN.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdw3 Qdw4 Qdw5 Qbe QbQ QoO QBy.
Definition cap(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition table0:=Yahy.
Lemma sound0 F:@Ydp F(YaN table0).
Proof. exact Yahz. Qed.
Definition amount1:=Eval vm_compute in match normal_quote_using cap(YaN table0) (Yh guestFn_ssz_split_var_list)with Some n=>n|None=>0 end.
Print amount1.
Definition row1:=Eval vm_compute in match Ydr(YaN table0)split_row with Some n=>n|None=>0 end.
Definition table1:=table0|+ (strlit "ssz_split_var_list",amount1).
Lemma sound1 F:@Ydp F(YaN table1).
Proof.
refine(YlN _ _ _(Yh guestFn_ssz_split_var_list)_ _(sound0 F)_ _).
- vm_compute;reflexivity.
- refine(YBz cap _(sound0 F)_ _ _ _).
+unfold Yh;cbn[guestFn_ssz_split_var_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylmc _ split_row _ row1 _(Ylmk _ _ _ _(Ylmm F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YeF _(sound0 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount2:=Eval vm_compute in match normal_quote_using cap(YaN table1) (Yh guestFn_decode_bytes_list)with Some n=>n|None=>0 end.
Print amount2.
Definition row2:=Eval vm_compute in match Ydr(YaN table1)Ylmf with Some n=>n|None=>0 end.
Definition table2:=table1|+ (strlit "decode_bytes_list",amount2).
Lemma sound2 F:@Ydp F(YaN table2).
Proof.
refine(YlN _ _ _(Yh guestFn_decode_bytes_list)_ _(sound1 F)_ _).
- vm_compute;reflexivity.
- refine(YBz cap _(sound1 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_bytes_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylmc _ Ylmf _ row2 _ Ylmu s r t k M E Nt W).
refine(YeF _(sound1 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount3:=Eval vm_compute in match normal_quote_using cap(YaN table2) (Yh guestFn_ssz_check_offsets)with Some n=>n|None=>0 end.
Print amount3.
Definition row3:=Eval vm_compute in match Ydr(YaN table2)Ylme with Some n=>n|None=>0 end.
Definition table3:=table2|+ (strlit "ssz_check_offsets",amount3).
Lemma sound3 F:@Ydp F(YaN table3).
Proof.
refine(YlN _ _ _(Yh guestFn_ssz_check_offsets)_ _(sound2 F)_ _).
- vm_compute;reflexivity.
- refine(YBz cap _(sound2 F)_ _ _ _).
+unfold Yh;cbn[guestFn_ssz_check_offsets body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylmc _ Ylme _ row3 _(Ylmk _ _ _ _(Ylml F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YeF _(sound2 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount4:=Eval vm_compute in match normal_quote_using cap(YaN table3) (Yh guestFn_decode_payload)with Some n=>n|None=>0 end.
Print amount4.
Definition table4:=table3|+ (strlit "decode_payload",amount4).
Lemma sound4 F:@Ydp F(YaN table4).
Proof.
refine(YlN _ _ _(Yh guestFn_decode_payload)_ _(sound3 F)_ _).
- vm_compute;reflexivity.
- refine(YBz cap _(sound3 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_payload body loop_obligations];repeat split.
+vm_compute;reflexivity.
Qed.
Definition amount5:=Eval vm_compute in match normal_quote_using cap(YaN table4) (Yh guestFn_decode_requests)with Some n=>n|None=>0 end.
Print amount5.
Definition row5:=Eval vm_compute in match Ydr(YaN table4)Ylmg with Some n=>n|None=>0 end.
Definition table5:=table4|+ (strlit "decode_requests",amount5).
Lemma sound5 F:@Ydp F(YaN table5).
Proof.
refine(YlN _ _ _(Yh guestFn_decode_requests)_ _(sound4 F)_ _).
- vm_compute;reflexivity.
- refine(YBz cap _(sound4 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_requests body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylmc _ Ylmg _ row5 _(Ylmk _ _ _ _(Ylmn F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YeF _(sound4 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount6:=Eval vm_compute in match normal_quote_using cap(YaN table5) (Yh guestFn_decode_stateless_input)with Some n=>n|None=>0 end.
Print amount6.
Definition row6:=Eval vm_compute in match Ydr(YaN table5)Ylmh with Some n=>n|None=>0 end.
Definition table6:=table5|+ (strlit "decode_stateless_input",amount6).
Lemma sound6 F:@Ydp F(YaN table6).
Proof.
refine(YlN _ _ _(Yh guestFn_decode_stateless_input)_ _(sound5 F)_ _).
- vm_compute;reflexivity.
- refine(YBz cap _(sound5 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_stateless_input body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(Ylmc _ Ylmh _ row6 _(Ylmk _ _ _ _(Ylmo F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YeF _(sound5 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
End Qdw6.
Module Qdw7.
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
Import QaY QT Qa01 Qbe Qpt Qb5 Qap QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QbQ.
Import panProps.
Import QtH Qq5 Qa00.
Local Opaque evaluate Yi.
Import QaR Qa32 Qa33 QaY QT Qbe Qpt Qb5 Qap QQ QN QbQ QtH Qq5 Qlv Qkj Qv9 QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QBy QAS QsX QkX Qei.
Import Qa39 QJ QmH Qv3 Qa3d Qgr QdVw Qdw6 QG Qpq.
Definition decoder_call_price:=Eval vm_compute in match Ydr(YaN table6)Yai0 with Some k=>k|None=>0 end.
Example decoder_call_quote:Ydr(YaN table6)Yai0=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YF Yacm+1823)+(YF Yacn+(Yab5+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->Qb5.Ybr s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Yacm Yacn).
apply YrZ.
- apply YaXC;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
intros r t k;exact(Yaaw(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YI _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_&Sh&_).
unfold Yacn;apply YaKq with(post:=fun _=>True);[exact Mm| |].
+intros ps p ret ls D;rewrite input_blob_decl in D;injection D as<- <- <-;split;[|auto].
exact(Yab6(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+intros u ls Mu _ r t k;exact(YeF _(sound6 F)_ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
Definition caught_decode_price:=YF YgX+(mapped_host_price+YaiA).
Lemma caught_decoder_work {F}:@YaiH F YgX caught_decode_price.
Proof.
intros s M D;apply YaKj;[exact M| |exact YaiB].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _<- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
Definition main_marks(p:prog 64):option N:=match p with|panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YaXI p else None|DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some YaiC else None|_=>None end.
Definition main_clear_price:=YF Ya1m+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ya1n= [(Ya1m,main_clear_price);(YgX,caught_decode_price);(Ya1d,YaiC)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=if bool_decide(f=strlit "htr_new_payload_request")then Some hash else if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaN YaiF f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ya1n.
Definition main_tail_fixed:=Eval vm_compute in caught_decode_price+1886.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+YaiC))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change YaiC with 1317.
assert(E:main_tail_fixed=caught_decode_price+1886)by(vm_compute;reflexivity);rewrite E;lia.
Qed.
Local Opaque YaN YaiF main_marks caught_decode_price Yl8l mapped_host_price.
Theorem initial_main {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->Yb0 root start(Yh guestFn_htr_new_payload_request)hash ->Yb0 root start(Yh guestFn_verify_stateless_new_payload)verify ->Yb0 root start(Yh guestFn_main) (Yl8l+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Yl8j _ _ _ _ checked_initial).
apply(Y4f main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply YdP;exact(YaiG _ _ _ _ _ D Q).
- apply YSN;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply YdP;intros s r t k M;exact(YaXG s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(YajD _ _ _ _ Reach)Shared)r t k).
+apply YdP,YaiD.
- apply Yaiv.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl8o/\phase_ok Main(Yl8l+main_tail_fixed).
Proof.
split;[exact Yl8q|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(initial_main QG.entry_call(set_clock k s0)hash verify(Yall guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
Print main_tail_fixed.
End Qdw7.
Module Qdw8.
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
Import QaY QT Qbe QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QbQ.
Import panProps.
Local Opaque evaluate Yi.
Import QaR QaY QT Qbe QN QbQ Qkj QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QBy QAS QkX Qei.
Import QJ QmH Qv3 Qa3d Qgr QdVw QG Qpq QdIw Qdw7.
Import ListNotations.
  Definition Ylmv:=[strlit "evm_init";strlit "fork_init"].
Definition Ylmw:=List.fold_left requote Ylmv Yl8i.
Lemma Ylmx {F}:@Ydp F(YaN Ylmw).
Proof.
intros f ps p ret price D Q s r t k M.
assert(Env:Yik p s(YaN Yl8i)).
{ intros g args body sh n L V. apply YdP.
exact(Yl8j _ _ _ _ _ L V). }
exact(YkP6 p s Ylmv Yl8i Env f ps p ret price D Q s r t k(reached_root _ _)M).
Qed.
Definition Ylmy:=fine_prefix 14(YaN Ylmw) (Yh guestFn_main).
Definition short_price:N:=Eval vm_compute in match fst Ylmy with Some v=>v|None=>0 end.
Print short_price.
Example short_checked:Ylmy=(Some short_price,Ya1n).
Proof. vm_cast_no_check(eq_refl(Some short_price,Ya1n)). Qed.
Local Opaque YaN YaiF main_marks caught_decode_price short_price mapped_host_price.
Theorem Ylmz {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->Yb0 root start(Yh guestFn_htr_new_payload_request)hash ->Yb0 root start(Yh guestFn_verify_stateless_new_payload)verify ->Yb0 root start(Yh guestFn_main) (short_price+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Ylmx _ _ _ _ short_checked).
apply(Y4f main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply YdP;exact(YaiG _ _ _ _ _ D Q).
- apply YSN;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply YdP;intros s r t k M;exact(YaXG s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(YajD _ _ _ _ Reach)Shared)r t k).
+apply YdP,YaiD.
- apply Yaiv.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl8o/\phase_ok Main(short_price+main_tail_fixed).
Proof.
split;[exact Yl8q|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(Ylmz QG.entry_call(set_clock k s0)hash verify(Yall guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
End Qdw8.
Module Qdw9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8t Q8U.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E Qgn Qa0X Qa19 QfC Qa1J QdbR.
Definition Yln0 {F} (s:state 64 F)rank:= (rank=0/\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysa s hp fp sp root fs mode/\ rank=balance(w2n sp-w2n fp)fs mode.
Lemma Yln1 {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysa s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+due 0 t<=balance(w2n sp-w2n fp) (BranchFrame slot::fs)0/\ Yln0 t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(w2n sp-w2n fp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(balance(w2n sp-w2n fp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold balance;cbn[chain_work Ya9y];change(pending 0)with 0.
- change(pending 2)with 716.
assert(Z:due 0 t=1)by(unfold due;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(YlHD t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma Yln2 {F} (s t:state 64 F)hp fp sp root fs mode:Ysa s hp fp sp root fs mode ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+due mode t<=balance(w2n sp-w2n fp)fs mode/\ Yln0 t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)as(next&mode&_&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(balance(w2n sp-w2n fp) (f::fs)mode);split;[|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
{ unfold YoK in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold balance;change(due 2 t)with 171;change(pending 2)with 716;try change(pending 1)with 545;try change(pending 0)with 0;lia. }
unfold Ysa;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAB s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists 0;split;[unfold balance;match goal with|-context[due 0 ?u]=>pose proof(YlHD u)end;lia|left;split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(Yln1 s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(balance(w2n sp-w2n fp)fs 0);split;[unfold balance;cbn[chain_work Ya9y];pose proof(YlHD t);lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(reserved_iteration s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
exists(balance(w2n sp'-w2n fp)fs' mode);split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split].
Qed.
End Qdw9.
Module QdwA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA QdKa QdbW QcL QdbR Qdw9 QdbU.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Hypothesis Max:price<=54400000000000.
Definition Yln3:=100000000000.
Definition scan_cost_from_row n:=YF witness_scan+price+Yln3*n.
Definition running(s:state 64 F)n:=exists d,Yln0 s d/\ n=Yln3*d.
Theorem ranked_scan_from_row(s:state 64 F)rank:Yln0 s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan s=Some k ->k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W.
assert(I:running s(Yln3*rank))by(exists rank;auto).
assert(L:k+owed 0 r t<=YF witness_scan+price+(Yln3*rank)).
{ refine(Ykdh 0 _ _ running price _ _ _ s r t I E Nt _ W).
- intros;lia.
- intros z n v res u(d&Inv& ->)Guard NZ Clock Body Good j J.
destruct Inv as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
+change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
+pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
destruct res as[exit|].
*destruct exit;try(unfold owed;destruct(resumes _);lia);exfalso;exact(YaHw _ _ Body).
*destruct(Yln2(dec_clock z)u hp fp sp root frames mode Config Body)as(m&Lt&Next).
assert(Bill:j+YF witness_scan<=Yln3*due mode u).
{ assert(S:YF witness_scan<=100)by(vm_compute;discriminate).
unfold due,Yln3;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_cost(dec_clock z)u j _ Md D Map Body J).
destruct(mode=?0)eqn:Z;[|lia].
destruct(bool_decide(Ya u YeK(n2w 2)))eqn:U;[|lia].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
pose proof(YlHH(dec_clock z)u j Md U Map Body J);lia. }
exists(Yln3*m);fold witness_scan.
assert(S:0<YF witness_scan)by(vm_compute;reflexivity).
split;[unfold Yln3 in*;lia|split;[exists m;auto|unfold Yln3 in*;lia]]. }
unfold scan_cost_from_row;lia.
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan u=Some k ->k<=scan_cost_from_row(134*(scratchEnd-scratchStart)+716)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Yln0 entry(balance(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybv(n2w 0) /\ Ya entry YeK(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:balance(w2n sp-w2n fp) []1<=134*(scratchEnd-scratchStart)+716).
{ unfold balance;change(pending 1)with 545;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End RowPrice.
End QdwA.
Module QdwB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa19 Qa0Z Qgn Qa0X QaB Qa18 Qa6 Qa1D QdbP QdbO.
Definition due(mode:N):N:=if mode=? 1 then 680 else 221.
Definition pending(mode:N):N:=if mode=? 1 then 680 else if mode=? 2 then 901 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
Definition tally bytes fs mode:=41*bytes+374*chain_work fs+pending mode+221.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+680<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 901;change(pending 1)with 680;destruct f;cbn[chain_work Ya9y];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\ tally(residual hp')fs' mode+680<=tally(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry Ybv root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->YaH z next fp sp ->YbA next fp sp ->witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->Ya(YcU s(set_var YeK(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)by(intros;apply Ycw;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 680;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAI entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaH u next fp q);unfold YaH;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply Ycw;[discriminate|exact Top']|split;[apply Ycw;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdwB.
Module QdwC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8t Q8U.
Import Ast.
Import Parameters.
Import Qa10 QbB Qa1I Qa1E Qgn Qa0X Qa19 QfC Qa1J QdbO QdwB.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=41*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysa s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysa s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+221<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[chain_work Ya9y];change(pending 0)with 0;try change(pending 2)with 901;lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysa s hp fp sp root fs mode ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+due mode<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoK in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(due 2)with 221;change(pending 2)with 901;try change(pending 1)with 680;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAB s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(41*residual hp);split;[unfold tally;change(due 0)with 221;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[unfold tally,residual;cbn[chain_work Ya9y];change(due 0)with 221;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split].
Qed.
End QdwC.
Module QdwD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QdKZ QdKY QdKa QcL Qc6 QdpL.
Import QdbO QdwB QdwC QdIq QdZt QdbV QbY.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(res,t) ->res<>Some TimeOut ->source_work YF(snd Yis)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E Good W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yis,s)=evaluate(other,s))by(apply Ym2;exact G).
rewrite A in E.
destruct(YaD YF other s)as[k K].
assert(B:@Yb9 F YF other other_price)by exact(YeF _(capped_prices_sound F)_ _ other_quote).
pose proof(B s res t k Map E Good K)as L.
change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
Import QdbO QdwB QdwC.
Lemma scan_floor:floor_ok(snd Yis)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Hypothesis Fits:price<=67900000000000/\ 4100000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+41)/41.
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(Yv7 s hp H(proj2 B));apply N.div_le_lower_bound;[discriminate|].
change(w2n Yy)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];rewrite P in H;injection H as<-;unfold tally,residual;nia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->source_work YF witness_scan s=Some k ->k+owed C r t<=YF witness_scan+0+n.
Proof.
intros Start E Nt W.
refine(Ykdh C _ _ funded_inv 0 bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YeC _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
destruct Fits as(Max&High).
assert(Bill:j+YF witness_scan<=100000000000*due mode).
{ assert(S:YF witness_scan<=100)by(vm_compute;discriminate).
unfold due;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(other_exit res(dec_clock z)u j _ Md D Map Body Good J);lia. }
assert(Extra:j+C*room z<=bank(tally(residual hp)frames mode)).
{ pose proof Config as(_&Ptr&Ord&_).
rewrite(Yv7 z hp(proj1 Ptr) (proj1(proj2 Ord))).
change(w2n Yy)with 2952790016.
unfold bank;apply N.div_le_lower_bound;[discriminate|].
assert(Due:due mode<=pending mode+221)by(unfold due,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(due mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YF witness_scan)by(vm_compute;reflexivity).
assert(Spend:bank d+(j+YF witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+41))41 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(due mode)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End QdwD.
Module QdwE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas Qad QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QbQ QdKZ QdKY QcL Qc6.
Import panProps.
Import QdbO QdwB QdwC QdwD QbY.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n: (forall v,eval s e=Some v ->Yeh C(set_var key v s)q n) ->Yeh C s(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YF(Dec key sh e q)+j+owed C o z<=YF(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma scan_return(s:state 64 F)p e a:Yeh C s p a ->Yeh C s(Seq p(panLang.Return e)) (1+(a+YF(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YF(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YF(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YF(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.
Import QtT QdIq QdZd Qdba QoO.
Definition pair_table:=QdZd.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Ydp F(YaN pair_table).
Proof.
unfold pair_table;refine(YlN _ _ _ _ _ _(QdZd.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Ydr(YaN pair_table)(snd Yis)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Ydr(YaN pair_table)(snd Yis)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=4100000000000.
Definition body_allowance C:=YF witness_scan+23*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbA hp fp sp ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=67900000000000/\ 4100000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yeh C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yeh _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(tally(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Ysa;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry Ybv(n2w 0) /\ Ya entry YeK(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(tally(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(Yv7 s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold body_allowance;unfold bank,tally,residual in L;cbn[chain_work]in L;change(pending 1)with 680 in L;nia.
- exact(fun R=>proj2(YeC witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YF ?p] =>let x:=eval vm_compute in(YF p)in change(YF p)with x end;lia.
Qed.
End QdwE.
Module QdwF.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbQ Qa5W Qa5Y Qv2 Qa3J Qa5Z Qa5X Qbe Qa0Y Qb5 Qas QT QN QQ Qap QfC Qa0X Qbu QJ QdIq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdZV QdZq QdIn QsF.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5W Qb5 QT Qas Qa0Y QQ QaA QPl QdZd QdwA QdwE.
Lemma Yln4:decoder_row<=54400000000000.
Proof. vm_compute;discriminate. Qed.
Definition decoder_from_row price:=declaration_work(Yh guestFn__decode_witness_node_body) (1+scan_cost_from_row price(134*(scratchEnd-scratchStart)+716)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp: @Yb9 F YF(snd Yis)price ->price<=54400000000000 ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Qb5.Ybr s(Yh guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid Max M P O;apply YTJ.
eapply Ya9u;[|exact(ordered_scan_from_row price Paid Max s hp fp sp M P O)].
intros u bound r t k;exact(YaIX witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Yasa(YaN capped_prices) (Y1Y(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaN decoder_from_row Y1Y decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y1M F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(QdwE.pair_env F)_ _ QdwE.decoder_row_checked).
assert(Node:@Y79 F(strlit "_decode_witness_node") (Y1Y(decoder_from_row decoder_row))).
{ apply(YasZ _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasX F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row Yln4)). }
exact(YafD _ _ _(capped_prices_sound F) (YafL _ _ _(capped_prices_sound F)Node)Yaf5 _ _ _ capped_decoder_checked).
Qed.
  Theorem reached_decoder {F} root(start:state 64 F): (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->Yb0 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdwF.
Module QdwG.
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
Import Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcO Qgr QjT Qdq QdIq QtT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qrb QdwF.
Theorem decoder_capped:Yjq decoder_body capped_decoder_price.
Proof.
refine(Ybn _ _ _ YcE);intros input ctxt s0 k(_&_&_&_&_&_&_&_&_&W).
exact(reached_decoder _ _ W).
Qed.
Definition capped_state_init:N:=Eval vm_compute in match YkNs capped_decoder_price with Some k=>k|None=>0 end.
Print capped_state_init.
Example capped_init_checked:YkNs capped_decoder_price=Some capped_state_init.
Proof. vm_compute;reflexivity. Qed.
Theorem init_capped:phase_ok Init capped_state_init.
Proof. refine(YkKD _ _ _ _ _ decoder_capped);intros start D;exact(YkNt _ start _ _ capped_init_checked D). Qed.
End QdwG.
Module QdwH.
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
Import Qa47.
Import Qa49 Qa4A Qa4C Qa4E.
Local Open Scope fmap_scope.
Import Qdtv QdvR Qdv5 QdvT.
Section Free.
Context {a:N} {F:Type}.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with|crepLang.Tick=>true|crepLang.Seq x y=>ticks_only x&&ticks_only y|_=>false end.
Definition rebate(p:crepLang.prog a):N:=if ticks_only p then 1 else 0.
Fixpoint free_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>YakU s v e(free_layer lower q) |crepLang.Seq q r=>sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r) |crepLang.If e q r=>Ylk8 s e q r(free_layer lower q s) (free_layer lower r s) |crepLang.While e q=>loop_grade(free_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YBM k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>free_layer(fun _ _=>0) |Datatypes.S n=>free_layer(free_grade n)end.
Definition free_steps p(s:crepSem.state a F) :=free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End QdwH.
Module QdwI.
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
Import Qa47.
Import Qa49 Qa4A Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import Qdtv QdvR QdvT.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Import QdwH.
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint span(p:crepLang.prog a):N:=match p with|crepLang.Tick=>rate|crepLang.Seq x y=>span x+span y|_=>0 end.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate) |crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>if ticks_only q then seg r post-span q else seg q(seg r post) |crepLang.If e q r=>comparison_cost e+N.max(seg q(post+1)) (seg r(post+1)) |crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>(1+fee name+(post-rate)-rate) |Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with|crepLang.Tick=>rate-post|crepLang.Seq x y=>if ticks_only x then span x-seg y post+surplus y post else surplus x(seg y post) |crepLang.Dec _ _ x=>surplus x post|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->invoice name p<=fee name/\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+injection E as<- <-;exact(IHp1 _ _ _ L A G).
+exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as<- _;congruence.
Qed.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->g p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn[free_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;congruence. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok ltac:(intros ->;injection E as<- _;congruence))as bound.
unfold invoice in base_p.
assert(paid:N.of_nat(entry_fee name)+lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YBM due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok nt)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Yln5 lower p(s:crepSem.state a F)st:ticks_only p=true ->crepSem.evaluate(p,s)=(None,st) ->free_layer lower p s=1/\ rate*(crepSem.clock s-crepSem.clock st)=span p.
Proof.
revert s st;induction p;intros s st T E;try discriminate T;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- cbn[ticks_only]in T;apply Bool.andb_true_iff in T as[L R]. rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,s))as[[v|]m]eqn:A;[discriminate|].
destruct(IHp1 _ _ L A)as[X Y];destruct(IHp2 _ _ R E)as[U V].
cbn[free_layer span];unfold sequence_price,rebate;rewrite A,X,U,L;split;[reflexivity|].
pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
rewrite<-Y,<-V,<-N.mul_add_distr_l;f_equal;lia.
- destruct(crepSem.clock s=?0)eqn:Z;[discriminate|]. apply N.eqb_neq in Z;injection E as<-.
split;[reflexivity|]. change(rate*(crepSem.clock s-(crepSem.clock s-1))=rate).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;apply N.mul_1_r.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all:cbn[surplus seg free_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakU. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
unfold rebate.
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay ltac:(intros ->;injection E as<- _;congruence))as left.
destruct o as[o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros[= ->];injection E as<- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as<- <-;cbn[due]in*;lia. }
destruct(ticks_only p1)eqn:T;[destruct(Yln5 lower _ _ _ T A)as[One Paid]|].
all:cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold Ylk8. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T;rewrite E; [specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];destruct outcome as[[| | | | | | ]|];cbn[due]in*;lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok ltac:(intros ->;injection E as<- _;congruence))as body_bound.
assert(paid:comparison_cost e+free_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YJg due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+congruence.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End QdwI.
Module QdwJ.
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
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "bswap64")then 1%nat else if bool_decide(f=strlit "st_le32")then 1%nat else if bool_decide(f=strlit "st_be32")then 1%nat else if bool_decide(f=strlit "u256_from_word")then 1%nat else if bool_decide(f=strlit "u256_is_zero")then 1%nat else if bool_decide(f=strlit "u256_bit")then 0%nat else if bool_decide(f=strlit "u256_add_carry")then 1%nat else if bool_decide(f=strlit "u256_add")then 1%nat else if bool_decide(f=strlit "u256_sub")then 2%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "u256_mul")then 2%nat else if bool_decide(f=strlit "u256_mul_full")then 4%nat else if bool_decide(f=strlit "u256_divmod")then 1%nat else if bool_decide(f=strlit "u256_div")then 1%nat else if bool_decide(f=strlit "u256_to_be32")then 1%nat else if bool_decide(f=strlit "sha256_block")then 66%nat else if bool_decide(f=strlit "sha256_pair")then 107%nat else if bool_decide(f=strlit "keccak_f1600")then 242%nat else if bool_decide(f=strlit "htab_item")then 1%nat else if bool_decide(f=strlit "fp_mul")then 20%nat else if bool_decide(f=strlit "fp_sqr")then 13%nat else if bool_decide(f=strlit "mod_half")then 1%nat else if bool_decide(f=strlit "ec_double")then 1%nat else if bool_decide(f=strlit "ec_add_affine")then 1%nat else if bool_decide(f=strlit "lst_push")then 1%nat else if bool_decide(f=strlit "stack_pop")then 1%nat else if bool_decide(f=strlit "rmd_f")then 2%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 19%nat else if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else if bool_decide(f=strlit "p256_ec_double")then 1%nat else if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else if bool_decide(f=strlit "fq_mul")then 35%nat else if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_add")then 1%nat else if bool_decide(f=strlit "bls_fp_sub")then 1%nat else if bool_decide(f=strlit "bls_fp_mul")then 22%nat else if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else if bool_decide(f=strlit "fp2_set_one")then 1%nat else if bool_decide(f=strlit "fp2_add")then 2%nat else if bool_decide(f=strlit "fp2_mul")then 1%nat else if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else if bool_decide(f=strlit "fp2_scale")then 1%nat else if bool_decide(f=strlit "fp6_sub")then 1%nat else if bool_decide(f=strlit "g1_add")then 1%nat else if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else if bool_decide(f=strlit "fn_mul")then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else if bool_decide(f=strlit "u256_sub")then 1%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "sha256_block")then 49%nat else if bool_decide(f=strlit "sha256_pair")then 79%nat else if bool_decide(f=strlit "keccak_f1600")then 137%nat else if bool_decide(f=strlit "fp_mul")then 15%nat else if bool_decide(f=strlit "fp_sqr")then 11%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 13%nat else if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else if bool_decide(f=strlit "fq_mul")then 27%nat else if bool_decide(f=strlit "op_dispatch")then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "compute_jumpdests")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition cheap(q:prog 64):bool:=match q with|Seq(Assign _ x _)_=>bool_decide(x=strlit "again") |Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q") |Dec x _ _ _=>bool_decide(x=strlit "left") |_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with|If _ p r=>short_go p||short_go r|Assign _ x _=>bool_decide(x=strlit "go") |_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with|If e p r=>If e(delay p)(delay r) |Assign _ _ _=>q|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t) |_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with|Dec x _ _ _=>bool_decide(x=strlit "mid") |Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) || (bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b)) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(sparse(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End QdwJ.
Module QdwK.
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
Import QdwI QdwJ.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))QdwJ.down.
Definition fee_step r(f:funname->N):=let m:=alist_to_fmap(List.map(fun p=>(fst p,invoice f r(fst p) (snd p)))prgs)in fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee5:=fees 5 26.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=andb(N.leb(invoice f 5(fst p) (snd p)) (f(fst p))) (N.leb(cycles f 5(snd p))5).
Lemma checked_table:List.forallb(entry_ok fee5)prgs=true/\ fee5(strlit "main")<=5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate5:table_rate fee5 5(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap QdwJ.down)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP QdwJ.down name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End QdwK.
Module QdwL.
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
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition reserve(f:funname) :nat:=if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "run_frames")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"process_general_purpose_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"validate_headers";"_decode_witness_node_body";"trie_walk";"sort_elems";"compute_jumpdests";"is_valid_versioned_hashes"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 1%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(mark n b) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(prefix(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=mark(reserve(name f))(body f);fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End QdwL.
Module QdwM.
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
Import Qa48 Qa49.
Local Open Scope fmap_scope.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee(n:funname):nat:=if bool_decide(n=strlit "sha256_block")then 25%nat else if bool_decide(n=strlit "sha256_pair")then 43%nat else if bool_decide(n=strlit "fq_mul")then 8%nat else O.
Fixpoint cticks(k:nat)(p:crepLang.prog a) :=match k with O=>p|Datatypes.S j=>crepLang.Seq crepLang.Tick(cticks j p)end.
Definition billed(m:fmap funname(list N*crepLang.prog a)):=FMAP_MAP2(fun '(name,(ns,p))=>(ns,cticks(entry_fee name)p))m.
Definition charge(s:crepSem.state a F):=crepSem.set_code(billed(crepSem.code s))s.
Definition code_rel ctxt m:=crep_to_loopProof.code_rel ctxt(billed m).
Definition rels(s:crepSem.state a F) (t:loopSem.state a F)ctxt l:=state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\ locals_rel ctxt l(crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l:rels s t ctxt l ->crepSem.clock s=clock t.
Proof. intros(S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->FLOOKUP(billed m)f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval(charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p:crepLang.prog a) (s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck u,ck<=budget/\ evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(nc_res res,u) /\ state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\ globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\ nc_post ctxt l res s1 u.
Definition atomic {a}(p:crepLang.prog a):Prop:=match p with|crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False|_=>True end.
Lemma atom_code {a F} p(s:crepSem.state a F)r u:atomic p ->crepSem.evaluate(p,s)=(r,u) ->crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn[atomic];intros A E;try contradiction;rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?eval_charge;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation(p:crepLang.prog a)b:crep_block_ticks p=Some b ->atomic p ->forall s:crepSem.state a F,simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct(Qa49.source_block_simulation p b P(charge s)r(charge u)t ctx l(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval:forall(s:crepSem.state a F) (e:crepLang.exp a)v t ctxt tmp l p le ntmp nl,crepSem.eval s e=SOME v/\ state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\ locals_rel ctxt l(crepSem.locals s) (locals t) /\ compile_exp ctxt tmp l e= (p, (le, (ntmp,nl))) /\ vmax ctxt<tmp ->exists ck st,evaluate(nested_seq p,set_clock(clock t+ck)t) = (NONE,st) /\ eval st le=SOME(wlab_wloc v) /\ state_rel s st/\ mem_rel(crepSem.memory s) (memory st) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals st) /\ code_rel ctxt(crepSem.code s) (code st) /\ locals_rel ctxt nl(crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval(charge s)e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End QdwM.
Module QdwN.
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
Import Qa47.
Import Qa48 Qa4A Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import QdwM.
Lemma expression_clock_witness {a F} ps price(s:crepSem.state a F)t ctxt l ck st:YakE ps=Some price ->rels s t ctxt l ->evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->crepSem.clock s=clock st ->ck=price.
Proof. exact(Qa47.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a:N} {F:Type}.
Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n:simulation_within c1 s m -> (forall u,crepSem.evaluate(c1,s)=(None,u) ->simulation_within c2 u(n u)) ->simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H.
rewrite crepSem.fcl_evaluate in H.
destruct(crepSem.evaluate(c1,s))as[r1 st]eqn:E1.
assert(ok:r1<>Some crepSem.Error)by(intros ->;injection H as<- _;exact(Hne eq_refl)).
destruct(first r1 st t ctxt l E1 ok Hr)as(ck1&t1&B1&T1&R1&R2&R3&R4&P1).
destruct r1 as[r|].
- injection H as<- <-. exists ck1,t1;split; [exact B1|]. split.
+cbn[compile];rewrite ev_Seq,T1. destruct r;reflexivity.
+repeat(split; [assumption|]);exact P1.
- cbn[nc_res nc_post]in T1,P1.
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))as(ck2&t2&B2&T2&S1&S2&S3&S4&P2).
exists(ck1+ck2),t2;split; [lia|]. split.
+assert(ok1: (None:option(result a))<>Some TimeOut)by discriminate.
pose proof(evaluate_add_clock_eq _ _ _ _ ck2(conj T1 ok1))as T.
rewrite set_clock_set_clock in T;cbn[clock set_clock]in T;rewrite<-N.add_assoc in T.
cbn[compile];rewrite ev_Seq,T;exact T2.
+repeat(split; [assumption|]);exact P2.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem branch_simulation(s:crepSem.state a F)e c1 c2 m n:simulation_within c1 s m ->simulation_within c2 s n ->simulation_within(crepLang.If e c1 c2)s(branch_price s e m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold branch_price.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
set(c:=if negb(bool_decide(w=n2w 0))then c1 else c2)in H.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakJ e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose:simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')as(ck2&t1&B&T&Q1&Q2&Q3&Q4&P).
assert(Hbr:forall k,evaluate(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),set_clock(clock t+ (ck1+k))t) =let '(r,s0) :=cut_res l(evaluate(compile ctxt l c,set_clock(clock st+k)st'))in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros k. assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_nested_app _ _ _ _(ev_add1 _ _ _ _ _ E Hnt k)). cbn[nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _(Word w))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn;cbn[evaluate_body].
cbn[set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct(decide(tmp=tmp))as[_|]; [|congruence]. cbv beta iota zeta.
cbn[word_cmp]. unfold c. destruct(negb _);reflexivity. }
destruct res as[r|].
- exists(ck1+ck2),t1. split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T.
destruct r;reflexivity.
+repeat(split; [assumption|]). exact P.
- cbn[nc_res nc_post]in T,P.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T Hnt 1)as T1.
exists(ck1+ (ck2+1)), (dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1+1)t1))).
split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. apply ev_Skip.
+split.
{ destruct Q1 as(A1&A2&A3&A4&A5&A6&A7). unfold state_rel. loop_cbn.
repeat split;try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem declaration_simulation(s:crepSem.state a F)v e prog b: (forall w,crepSem.eval s e=Some w ->let u:=crepSem.set_locals(crepSem.locals s|+ (v,w))s in simulation_within prog u(b u)) ->simulation_within(crepLang.Dec v e prog)s(YakU s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold YakU.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as<- _;congruence].
set(sv:=crepSem.set_locals(crepSem.locals s|+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as<- <-.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l p le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakJ e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1:=set_var tmp(wlab_wloc value)st).
assert(Hvt:vmax ctxt<tmp)by lia.
assert(Hr1:rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)as(ck2&t1&bound&T&Q1&Q2&Q3&Q4&P).
exists(ck1+ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
assert(Hpost: (r0=NONE \/ (exists n,r0=SOME(crepSem.Break n)) \/ (exists n,r0=SOME(crepSem.Continue n))) ->locals_rel ctxt l(crepSem.res_var(crepSem.locals st0) (v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' :locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0&Hn0&Hn0d&_).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t:n0<>tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog) (set_clock(clock st1+ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res]; [left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
split.
{ cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn[dec_ctxt vmax];pose proof(proj1(proj2 R5)_ _ Hn0);lia].
intros v' m Hf. cbn[dec_ctxt vars]in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct(decide(v=v'))as[->|Hne'].
- injection Hf as<-. exact Hn0t.
- intros Heq. apply Hne'. rewrite<- Heq in Hf.
exact(proj1 R5 v v' n0 n0(conj Hn0(conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in*. rewrite domain_insert.
right;exact Hn0d. }
destruct r0 as[[]|];cbn[nc_post];try exact Logic.I.
- congruence.
- apply Hpost;right;left;eexists;reflexivity.
- apply Hpost;right;right;eexists;reflexivity.
- apply Hpost;left;reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a:N} {F:Type}.
Variable e:crepLang.exp a.
Variable c:crepLang.prog a.
Variables budget body:crepSem.state a F ->N.
Theorem while_step s limit: (forall w,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) -> (crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=limit) -> (forall w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s)+YJg r(budget st)<=limit/\ ((r=None \/r=Some(crepSem.Continue 0)) ->simulation_within(crepLang.While e c)st(budget st))) ->simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price YaE8.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
assert(Hk:crepSem.clock s=clock t)by apply(rels_clock _ _ _ _ Hr).
assert(Hsub:domain l SUBSET domain(locals t))by apply Hr.
destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(negb(bool_decide(w=n2w 0)))eqn:Ew.
- destruct(crepSem.clock s=? 0)eqn:Ec.
+injection H as<- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+apply N.eqb_neq in Ec.
set(u:=dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru:rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' :crepSem.eval(crepSem.dec_clock s)e=SOME(panSem.Word w))by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakJ e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne:r<>SOME crepSem.Error)by(intros ->;cbn in H;injection H as<- _;congruence).
assert(nw:w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(YaE8 _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')as(ck2&t2&B2&T&Q1&Q2&Q3&Q4&P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop:forall K,evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,set_clock(clock t+ (ck1+K))t) =match(let '(r,s0) :=cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),set_clock(clock st' +K)st'))in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end)with| (NONE,s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,s) | (SOME(Continue 0),s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,s) | (SOME(Break 0),s) =>cut_res l(NONE,s) | (res,s) => (exit_loop res,s)end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite<- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt:forall r',q=SOME r' ->r' <>TimeOut ->forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2+j))st') = (q,set_clock(clock t2+j)t2))by(intros r' ->Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | |k|k|vs|eid|f]|];subst q.
*congruence.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct k as[|k].
-- injection H as<- <-.
exists(ck1+ (ck2+1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YJg]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-   injection H as<- <-.
set(u:=set_locals(inter(locals t)l)t).
assert(Hru:rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakJ e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' :=set_var tmp(Word w)st).
assert(Hl2:locals_rel ctxt l(crepSem.locals s) (locals st'))by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
assert(wz:w=n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
pose proof Ee as zero_guard;rewrite wz in zero_guard;pose proof(exit_price ltac:(congruence))as exit_bound.
exists(ck1+2), (set_locals(inter(locals st')l)st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace(clock t+ (ck1+2))with(clock t+ ((ck1+1) +1))by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change(set_locals(inter(locals t)l)t)with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn[cut_res IS_SOME]. cbv beta iota.
change(set_clock(clock st+1) (set_var tmp(Word w)st))with(set_clock(clock st' +1)st').
apply cut_exit. apply Hl2. }
split; [unfold st';srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut;exact Hl2.
Qed.
Hypothesis priced_body:forall s,simulation_within c s(body s).
Hypothesis exit_price:forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=budget s.
Hypothesis YaE8:forall s w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s) +YJg r(budget st) <=budget s.
End WhilePrice.
End QdwN.
Module QdwO.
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
Import Qa47.
Import Qa48 Qa49.
Local Open Scope fmap_scope.
Import Qa4E QdwM.
Section Calls.
Context {a:N} {F:Type}.
Definition priced_execution p(s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck q u,ck<=budget/\ evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\ state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\ globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\ q=nc_res res/\ nc_post ctxt l res s1 u.
Lemma execution_price p s b:priced_execution p s b<->simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q&u&B&E&S&M&G&C& -> &P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u&B&E&S&M&G&C&P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:evaluate(compile ctx live p,set_clock n t)=(q,u) ->evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s:crepSem.state a F)caltyp fname argexps callee handler: (forall p st,call_entry s fname argexps p st ->simulation_within p st callee) -> (forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) ->call_entry s fname argexps p st ->crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->simulation_within(crepLang.Call caltyp fname argexps)s(comparisons argexps+ (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) +callee+YBM caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea; [|injection H as<- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))as[[prog0 newlocals]|]eqn:Elc; [|injection H as<- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns=? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as<- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE=>false|SOME(rts,_) =>negb(ALL_DISTINCT rts)end)eqn:Ert; [injection H as<- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1&R2&R3&R4&R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc&len&Hf&Hlen&_).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt+1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)as(ck1&st2&Eargs&Hgv&S1&S2&S3&S4&S5&Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee:ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta:YakP(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite<-(N.add_0_r(comparisons argexps));apply YakQ; [apply YakO;eapply YakI; [apply Forall_forall;intros;apply YakJ|exact C]|apply YakS]. }
pose proof(YakL _ _ delta _ _ _ E).
assert(same:clock t=clock st2)by(rewrite<- (rels_clock _ _ _ _ Hr0);apply S1).
cbn[clock set_clock]in*;lia. }
assert(Hdest:find_lab ctxt fname=loc)by(unfold find_lab;rewrite Hf;reflexivity).
rewrite Hdest.
set(lns:=GENLIST I len)in*.
set(nargs:=gen_temps tmp(LENGTH les))in*.
set(env:=fromAList(ZIP(lns,MAP wlab_wloc args))).
set(nctxt:=ctxt_fc(target ctxt) (funcs ctxt)ns lns).
set(body:=ocompile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert(Hlns:LENGTH lns=len)by(unfold lns;apply LENGTH_GENLIST_c).
assert(Hcode2:lookup loc(code st2) =SOME(lns,body)).
{ destruct(proj2 S4 fname ns _ Ebill)as(loc' &len' &Hf' &Hlen' &Hlook').
rewrite Hf in Hf'. injection Hf' as<- <-. exact Hlook'. }
assert(Hfind:forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' :forall k,get_vars nargs(set_clock k st2) =SOME(MAP wlab_wloc args))by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk:crepSem.clock s=clock st2)by apply S1.
assert(Hsub:domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq:forall extra rt1 rt2,evaluate(nested_seq(p++MAP2 Assign nargs les++ [Call rt1(SOME loc)nargs rt2]),set_clock(clock t+ (ck1+extra))t) =let '(r,s0) :=evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2+extra)st2)in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd:forall rts,ALL_DISTINCT rts=true ->ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt+1)) =true)by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s=? 0)eqn:Eck.
{   injection H as<- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YBM];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YBM];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb:=sb0)in*end.
set(tb:=set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb:rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl:ALL_DISTINCT lns=true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_&_&Hm). exact Hm. }
assert(Hm:MAP(crepSem.eval s)argexps=MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' :FLOOKUP(funcs ctxt)fname=SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1:LENGTH ns=LENGTH lns)by lia.
assert(HL2:LENGTH args=LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc(conj Edn(conj Hdl(conj HL1(conj HL2(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))as(C1&C2&C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne:rb<>SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as<- _. congruence. }
assert(entered:call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)Eb Hrbne Hrb)as(raw&q&t1&B2&T0&Q1&Q2&Q3&Q4&Eq&P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq:forall j,q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->q<>SOME TimeOut ->evaluate(body,set_clock(clock st2 - 1+ (ck2+j)) (set_locals env st2)) = (q,set_clock(clock t1+j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0:q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->evaluate(body,set_clock(clock st2 - 1+ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | |k|k|retvs|eid|f]|];cbv beta iota in H;subst q.
- congruence.
-   injection H as<- <-. exists(ck1+ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
- cbn in H. injection H as<- _. congruence.
-   destruct caltyp as[[rts hdl]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs=? LENGTH rts)eqn:Elr;cbn[negb]in H; [|injection H as<- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers; [|injection H as<- _;congruence].
injection H as<- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)as(nl' &Enl&Lnl&Hdom&Hdist).
assert(Hrv:rt_vars(vars ctxt)rts(vmax ctxt+1) =nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X:=set_vars nl' (MAP wlab_wloc retvs) (set_locals(inter(locals st2)l) (set_clock(clock t1+1)t1))).
assert(HX:domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in*. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1+ (ck2+1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
*cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2+1)_ env body _ _(Hgv' _) (Hfind _)ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
*split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite<- Elr. reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-   destruct caltyp as[[rts[[eid' ph]|]]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en:=vmax ctxt+1).
set(cpe:=compile ctxt l ph).
set(L2:=inter(locals st2)l).
assert(Hlook:forall k,lookup en(locals(set_var en(Word eid) (set_locals L2(set_clock k t1)))) =SOME(Word eid)).
{ intros k. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide(en=en)); [reflexivity|congruence]. }
destruct(bool_decide(eid=eid'))eqn:Eeq.
*apply bool_decide_spec in Eeq. subst eid'.
set(sh:=crepSem.set_locals(crepSem.locals s)stb).
set(th:=set_var en(Word eid) (set_locals L2 t1)).
assert(Hrh:rels sh th ctxt l).
{ split; [unfold th,sh;pose proof Q1 as Q1';srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut;exact S5|unfold en;lia]. }
assert(Hlth:crepSem.eval_lt(ph,sh) (crepLang.Call(SOME(rts,SOME(eid,ph)))fname argexps,s)).
{ pose proof(crepSem.evaluate_clock _ _ _ _ Eb)as Hcb.
unfold crepSem.eval_lt. cbn[fst snd]. left. unfold sh,sb in*.
cbn[crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock]in*. lia. }
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)as(ck3&q3&t3&B3&T3&W1&W2&W3&W4&Eq3&P3).
assert(Hev:forall E3,evaluate(Seq Tick cpe,set_var en(Word eid) (set_locals L2(set_clock(clock t1+ (1+ck3+E3))t1))) =evaluate(cpe,set_clock(clock th+ (ck3+E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with|- context[(?x=? 0)] =>replace(x=? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with|- evaluate(?p, ?x) =evaluate(?p, ?y) =>replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1+ (ck2+ (1+ck3+0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+0))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. replace(ck3+0)with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++repeat(split; [assumption|]). exact P3.
-- assert(Hres:res=NONE)by(destruct res as[[]|];cbn in Eq3;congruence).
subst res. cbn[nc_post]in P3.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T3 Hnt 2)as T3'.
set(Y:=set_locals(inter(locals t3)l)t3).
exists(ck1+ (ck2+ (1+ck3+2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3:domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3+2)t3)with(set_clock(clock(set_clock(clock t3+1)t3) +1) (set_clock(clock t3+1)t3))by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3+1)t3))l) (set_clock(clock t3+1)t3))with(set_clock(clock Y+1)Y)by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in*. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
*injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))), (call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
-- cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))), (call_env[] (set_var(vmax ctxt+1) (Word eid) (set_locals(inter(locals st2)l) (set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
*cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
*split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-   injection H as<- <-. exists(ck1+ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YBM];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
Qed.
End Calls.
End QdwO.
Module QdwP.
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
Import Qa47.
Import Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import QdwM QdwN QdwO.
Section ExecutionGrade.
Context {a:N} {F:Type}.
Definition grader:=crepLang.prog a ->crepSem.state a F ->N.
Definition call_parts(child:grader) (s:crepSem.state a F) (kind:option(list N*option(word a*crepLang.prog a)))name es:=match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with|Some args,Some(ns,p) =>if crepSem.clock s=? 0 then(0,0)else let st:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s)in(child p st,match kind with|Some(_,Some(eid,h)) =>match crepSem.evaluate(p,st)with| (Some(crepSem.Exception ex),u) =>if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0|_=>0 end|_=>0 end) |_,_=> (0,0)end.
Definition loop_grade(body more:crepSem.state a F ->N)e c(s:crepSem.state a F) :=match crepSem.eval s e with|Some(panSem.Word w) =>if negb(bool_decide(w=n2w 0))then if crepSem.clock s=? 0 then 0 else let st:=crepSem.dec_clock s in let '(r,u):=crepSem.evaluate(c,st)in comparison_cost e+body st+YJg r(more u)else comparison_cost e+2|_=>0 end.
Fixpoint grade_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>YakU s v e(grade_layer lower q) |crepLang.Seq q r=>sequence_price q s(grade_layer lower q s) (grade_layer lower r) |crepLang.If e q r=>branch_price s e(grade_layer lower q s) (grade_layer lower r s) |crepLang.While e q=>loop_grade(grade_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YBM k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>grade_layer(fun _ _=>0) |Datatypes.S n=>grade_layer(execution_grade n)end.
Definition crep_steps p(s:crepSem.state a F) :=execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower:grader)s k name es: (forall p st,crepSem.clock st<crepSem.clock s ->simulation_within p st(lower p st)) ->let '(bc,hc):=call_parts lower s k name es in simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YBM k hc).
Proof.
intros small. destruct(call_parts lower s k name es)as[bc hc]eqn:parts.
apply reachable_call_simulation.
- intros p st(args&ns&A&L&fuel& ->).
unfold call_parts in parts;rewrite A,L in parts.
pose proof fuel as positive;apply N.eqb_neq in fuel;rewrite fuel in parts;injection parts as<- _.
apply small;cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals];lia.
- intros rts eid h p st u -> (args&ns&A&L&fuel& ->)run.
unfold call_parts in parts;rewrite A,L in parts;pose proof fuel as positive;apply N.eqb_neq in fuel.
rewrite fuel,run in parts;unfold bool_decide in parts;destruct(decide(eid=eid)); [|congruence].
injection parts as _<-. apply small. pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]in*;lia.
Qed.
Lemma layer_sound(lower:grader)cap: (forall p st,crepSem.clock st<cap ->simulation_within p st(lower p st)) ->forall p s,crepSem.clock s<=cap ->simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply branch_simulation; [apply IHp1|apply IHp2];assumption.
- apply(while_step e p(lower(crepLang.While e p)) (grade_layer lower p)).
+intros;apply IHp;cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock];lia.
+intros guard. unfold loop_grade;rewrite guard;unfold bool_decide;destruct(decide(n2w 0=n2w 0)); [cbn;lia|congruence].
+intros w r st guard nw fuel run;split.
*unfold loop_grade;rewrite guard. unfold bool_decide;destruct(decide(w=n2w 0)); [congruence|].
pose proof fuel as positive;apply N.eqb_neq in fuel;cbn[negb];rewrite fuel,run;lia.
*intros _;apply small;pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock]in*;lia.
- pose proof(call_grade_sound lower s o f es ltac:(intros;apply small;lia))as K. destruct(call_parts lower s o f es);exact K.
Qed.
Lemma execution_grade_sound fuel p s: (N.to_nat(crepSem.clock s)<=fuel)%nat ->simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s:simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End QdwP.
Module QdwQ.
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
Import Qa47.
Import Qa49 Qa4A Qa4B Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import QdwM QdwP.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate) |crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post) |crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1|crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>(N.of_nat(entry_fee name)+fee name)-rate|Some(_,None)=>1+((N.of_nat(entry_fee name)+fee name)+(post-rate)-rate) |Some(_,Some(_,h))=>3+((N.of_nat(entry_fee name)+fee name)+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->seg p 0<=fee name/\ cycles p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->g p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YBM due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YBM due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[eapply call_segment;eassumption].
all:cbn[seg grade_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakU. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o as[o|]; [destruct o;injection E as<- <-;cbn[due]in*;lia|]. cbn[due]in left.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok). replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ post C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ post C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YJg due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End QdwQ.
Module QdwR.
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
Definition join(x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with|crepLang.Dec n e q=>crepLang.Dec n e(erase q) |crepLang.Seq x y=>join(erase x) (erase y) |crepLang.If e x y=>crepLang.If e(erase x) (erase y) |crepLang.While e q=>crepLang.While e(erase q) |crepLang.Call(Some(v,Some(k,q)))f es=>crepLang.Call(Some(v,Some(k,erase q)))f es|_=>p end.
End QdwR.
Module QdwS.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QdvT QdwH QdwR Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Section Transport.
Context {F:Type}.
Definition stripped(s:crepSem.state 64 F)k:=set_clock k(set_code(FMAP_MAP2(fun '(_,(ns,p))=>(ns,erase p)) (code s))s).
Definition follows(g h:@grader 64 F)p(s:crepSem.state 64 F) :=forall r t k,crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->clock s<=k ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s k)=(r,stripped t l) /\ h(erase p) (stripped s k)<=g p s.
Lemma Yln6(p:crepLang.prog 64):ticks_only p=true->erase p=crepLang.Tick.
Proof.
induction p;cbn[ticks_only];intro H;try discriminate;try reflexivity.
apply Bool.andb_true_iff in H as[L R]. cbn[erase];rewrite IHp1,IHp2 by assumption;reflexivity.
Qed.
Lemma Yln7 g h(s:crepSem.state 64 F)p q:follows(free_layer g) (grade_layer h)p s -> (forall m,crepSem.evaluate(p,s)=(None,m)->follows(free_layer g) (grade_layer h)q m) ->follows(free_layer g) (grade_layer h) (crepLang.Seq p q)s.
Proof.
intros P Q r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run;rewrite crepSem.fcl_evaluate in Run.
cbn[erase grade_layer free_layer];unfold sequence_price.
destruct(crepSem.evaluate(p,s))as[a m]eqn:A.
destruct(P a m k A ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)Le)as(j&J&B&C).
unfold join;remember(erase p)as x in B,C|-*.
assert(No:x<>crepLang.Tick ->rebate p=0).
{ intro N;unfold rebate;destruct(ticks_only p)eqn:T;[exfalso;apply N;rewrite Heqx;now apply Yln6|reflexivity]. }
destruct a as[r0|].
- injection Run as<- <-. exists j;split;[exact J|].
assert(N:x<>crepLang.Tick).
{ intros ->;rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[injection B as<- _;contradiction|discriminate]. }
destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z;rewrite No by exact N;destruct x;try congruence; (split;[exact B|lia]). }
replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;reflexivity|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
- destruct(Q m eq_refl r t j Run Good Nt J)as(l&L&D&E).
destruct(classic(x=crepLang.Tick))as[->|N].
+rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[discriminate|]. apply(f_equal snd)in B;cbn[snd]in B.
assert(Eq:stripped s k=stripped m k).
{ change(set_clock k(dec_clock(stripped s k))=set_clock k(stripped m j)).
now rewrite B. }
destruct(Q m eq_refl r t k Run Good Nt ltac:(pose proof(crepSem.evaluate_clock _ _ _ _ A);lia))as(l' &L' &D' &E').
exists l';split;[exact L'|]. rewrite Eq;split;[exact D'|lia].
+destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z in D|-*;rewrite crepSem.evaluate_eqn in D;cbn[crepSem.evaluate_body]in D.
destruct(_=?0);[injection D as<- _;contradiction|].
assert(U:r=None)by exact(eq_sym(f_equal(@fst _ _)D));subst r.
assert(Eq:stripped m j=stripped t j).
{ change(set_clock j(dec_clock(stripped m j))=set_clock j(stripped t l)).
apply(f_equal snd)in D;cbn[snd]in D;now rewrite D. }
exists j;split;[pose proof(crepSem.evaluate_clock _ _ _ _ Run);lia|].
rewrite No by exact N;rewrite<-Eq;destruct x;try congruence; (split;[exact B|lia]). }
exists l;split;[exact L|]. replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;exact D|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
Qed.
End Transport.
End QdwS.
Module QdwT.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QdvR QdvT QdwH QdwR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdwS Qa4C.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Yln8(s:crepSem.state 64 F)k:eval(stripped s k)=eval s.
Proof. unfold stripped;rewrite crepProps.eval_set_clock,crepProps.eval_set_code;reflexivity. Qed.
Lemma Yln9 g h(s:crepSem.state 64 F)e p q:follows(free_layer g) (grade_layer h)p s ->follows(free_layer g) (grade_layer h)q s ->follows(free_layer g) (grade_layer h) (crepLang.If e p q)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold Ylk8.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite Yln8.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
- destruct(Q r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
Qed.
Lemma YlnA g h(s:crepSem.state 64 F)v e p: (forall w,eval s e=Some w ->follows(free_layer g) (grade_layer h)p(set_locals(locals s|+ (v,w))s)) ->follows(free_layer g) (grade_layer h) (crepLang.Dec v e p)s.
Proof.
intros P r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold YakU.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite Yln8.
destruct(eval s e)as[w|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
set(x:=set_locals(locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,x))as[a u]eqn:A.
pose proof(f_equal fst Run)as R;cbn[fst]in R;subst a.
apply(f_equal snd)in Run;cbn[snd]in Run;subst t.
destruct(P w eq_refl r u k A Good Nt Le)as(l&L&E&D).
exists l;split;[exact L|].
change(set_locals(locals(stripped s k) |+ (v,w)) (stripped s k))with(stripped x k).
fold x in E,D. rewrite E;split;[reflexivity|lia].
Qed.
End Transport.
End QdwT.
Module QdwU.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QdvT QdwH QdwR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdwS Qa4D.
Local Open Scope fmap_scope.
Import QdwT.
Section Transport.
Context {F:Type}.
Lemma YlnB g h(s:crepSem.state 64 F)e p:follows(free_layer g) (grade_layer h)p(dec_clock s) -> (forall m,clock m<clock s ->follows g h(crepLang.While e p)m) ->follows(free_layer g) (grade_layer h) (crepLang.While e p)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold loop_grade.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite ?crepSem.fcl_evaluate in Run|-*;rewrite Yln8.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _);[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(clock s=?0)eqn:Z;[injection Run as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
change(dec_clock(stripped s k))with(stripped(dec_clock s) (k-1)).
destruct(crepSem.evaluate(p,dec_clock s))as[a m]eqn:A.
assert(Ok:a<>Some crepSem.TimeOut)by(intros ->;injection Run as<- _;contradiction).
assert(Cs:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1)A ltac:(intros ->;injection Run as<- _;contradiction)Ok ltac:(lia))as(j&J&B&C);rewrite B.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
destruct a as[[ | | [|i] | [|i] | | | ]|];cbn[YJg]in*;try solve[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:destruct(Q m ltac:(lia)r t j Run Good Nt J)as(l&L&D&E);cbn[erase]in D,E;exists l;split;[exact L|split;[exact D|lia]].
Qed.
End Transport.
End QdwU.
Module QdwV.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QdvT QdwH QdwR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdwS QdwT Qa4E.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YlnC g h(s:crepSem.state 64 F)kind name es: (forall p m,clock m<clock s ->follows g h p m) ->follows(free_layer g) (grade_layer h) (crepLang.Call kind name es)s.
Proof.
intros IH r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run.
cbn[grade_layer free_layer];unfold call_parts.
destruct(OPT_MMAP(eval s)es)as[args|]eqn:A;[|injection Run as<- _;contradiction].
unfold lookup_code in Run.
destruct(FLOOKUP(code s)name)as[[ns p]|]eqn:L;[|injection Run as<- _;contradiction].
destruct(andb _ _)eqn:V;[|injection Run as<- _;contradiction].
destruct(match kind with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:K;[injection Run as<- _;contradiction|].
destruct(clock s=?0)eqn:Z;[injection Run as<- _;contradiction|apply N.eqb_neq in Z].
set(x:=set_locals(FEMPTY|++ZIP(ns,args))(dec_clock s))in*.
rewrite crepSem.fcl_evaluate in Run.
destruct(crepSem.evaluate(p,x))as[a m]eqn:P.
assert(X:clock x=clock s-1)by reflexivity.
destruct(IH p x ltac:(lia)a m(k-1)P ltac:(intros ->;injection Run as<- _;contradiction)ltac:(intros ->;injection Run as<- _;contradiction)ltac:(lia))as(j&J&B&C).
pose proof(crepSem.evaluate_clock _ _ _ _ P).
assert(L':FLOOKUP(code(stripped s k))name=Some(ns,erase p)).
{ unfold stripped;cbn[code set_clock set_code];rewrite FLOOKUP_FMAP_MAP2,L;reflexivity. }
destruct kind as[[rts[[tag q]|]]|];cbn[erase grade_layer free_layer]in*;unfold call_parts;rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body]in*;rewrite Yln8,A;unfold lookup_code;rewrite L',V;cbn beta iota in*;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;change(set_locals(FEMPTY|++ZIP(ns,args))(dec_clock(stripped s k)))with(stripped x(k-1));rewrite B.
all:destruct a as[[ | |n|n|vs|eid|f]|];cbn[YBM]in*;try solve[injection Run as<- _;contradiction].
all:try solve[repeat match type of Run with context[if ?b then _ else _]=>destruct b end;injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:change(locals(stripped s k))with(locals s).
all:try solve[destruct(negb(LENGTH vs=? LENGTH rts));[injection Run as<- _;contradiction|];destruct(OPT_MMAP(FLOOKUP(locals s))rts);[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]|injection Run as<- _;contradiction]].
destruct(bool_decide(eid=tag));[|injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
set(z:=set_locals(locals s)m)in*.
destruct(IH q z ltac:(change(clock z)with(clock m);lia)r t j Run Good Nt J)as(l&L0&D&E).
change(set_locals(locals s)(stripped m j))with(stripped z j).
exists l;split;[exact L0|split;[exact D|lia]].
Qed.
End Transport.
End QdwV.
Module QdwW.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qdtv QdvT QdwH QdwR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdwS QdwT.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YlnD g h(s:crepSem.state 64 F)p:atomic p ->follows(free_layer g) (grade_layer h)p s.
Proof.
destruct p;cbn[atomic];intros At r t k E Good Nt Le;try contradiction;cbn[erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?Yln8;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];try solve[injection E as<- _;contradiction].
injection E as<- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End QdwW.
Module QdwX.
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
Import Qa4F.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QdvT QdwH QdwR.
Import crepSem.
Local Opaque crepSem.evaluate.
Import QdwS QdwT QdwU.
Local Open Scope fmap_scope.
Import QdwV QdwW.
Section Transport.
Context {F:Type}.
Lemma YlnE g h cap: (forall p(s:crepSem.state 64 F),clock s<cap ->follows g h p s) ->forall p(s:crepSem.state 64 F),clock s<=cap ->follows(free_layer g) (grade_layer h)p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;try solve[apply YlnD;exact Logic.I];try solve[apply YlnC;intros;apply IH;lia].
- apply YlnA;intros;apply IHp;exact Le.
- apply Yln7;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply Yln9;[apply IHp1|apply IHp2];assumption.
- apply YlnB.
+apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+intros;apply IH;lia.
Qed.
Lemma YlnF n p(s:crepSem.state 64 F):clock s<=N.of_nat n ->follows(free_grade n) (execution_grade n)p s.
Proof.
revert p s;induction n;intros p s L;cbn[execution_grade free_grade].
- apply(YlnE _ _ 0);[intros;lia|exact L].
- apply(YlnE _ _(N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem YlnG p(s:crepSem.state 64 F)r t:crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s(clock s))=(r,stripped t l) /\ crep_steps(erase p) (stripped s(clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(YlnF(N.to_nat(clock s))p s ltac:(lia)r t(clock s)E Good Nt(N.le_refl _)).
Qed.
End Transport.
End QdwX.
Module QdwY.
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
Import Qa4J.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K QdwJ QdwK QdwS QdvW QdwX QdwI QdwR.
Definition YlnH input mem:=crepSem.set_code(alist_to_fmap QdwJ.down)(YEN input mem).
Definition proc64:= (funname*(list N*crepLang.prog 64))%type.
Definition YlnI(f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition YsP(f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=FMAP_MAP2(fun '(_,(ns,p))=>(ns,f p))m.
Lemma YlnJ f l:YsP f(alist_to_fmap l)=alist_to_fmap(YlnI f l).
Proof.
apply fmap_ext;intro name;unfold YsP,YlnI;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma YlnK:YlnI erase(YlnI crep_arith.simp_prog QdwJ.down)=YlnI crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl(YlnI crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque QdwJ.down FrontendCrep.crep YEN alist_to_fmap FMAP_MAP2.
Lemma YlnL {F} (s:crepSem.state 64 F)k c:YsP erase(YsP crep_arith.simp_prog c)=YsP crep_arith.simp_prog(crepSem.code s) ->stripped(YJX(crepSem.set_clock k(crepSem.set_code c s)))k=YJX(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal(fun d=>crepSem.set_code d(crepSem.set_clock k s))C).
Qed.
Lemma YlnM input mem k:stripped(YJX(crepSem.set_clock k(YlnH input mem)))k=YJX(crepSem.set_clock k(YEN input mem)).
Proof.
assert(C:YsP erase(YsP crep_arith.simp_prog(alist_to_fmap QdwJ.down))=YsP crep_arith.simp_prog(crepSem.code(YEN input mem))).
{ rewrite Yakp,!YlnJ,YlnK;reflexivity. }
unfold YlnH. apply YlnL. exact C.
Qed.
Theorem YlnN input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YlnH input mem))=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set(s:=crepSem.set_clock k(YlnH input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YJX s)=(r,YJX u))in run.
pose proof(free_steps_bound fee5 5 _ rate5(crepLang.Call None(strlit "main") []) (YJX s)r(YJX u))as B.
assert(C:crepSem.code(YJX s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap QdwJ.down)).
{ reflexivity. }
specialize(B C(N.le_0_l _)run ok Nt).
assert(Z:seg fee5 5(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee5(strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 QdwK.checked_table). }
rewrite Z,N.add_0_l in B. destruct(YlnG _ _ _ _ run ok Nt)as(l&_&_&Bound).
change(crepSem.clock(YJX s))with k in Bound;unfold s in Bound;rewrite YlnM in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End QdwY.
Module QdwZ.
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
Import QdvQ Qdve QdwY.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import Qmo Qa4o Qdvd.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (YlnH input Y5s))=(q,v) /\ q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o Qdvd.
Lemma charged_inputs cap:covered_clock cap ->local_runs cap ->Ylk7(6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(YlnN _ _ _ _ _ E O Nt)as grade.
destruct(loop_run_at_clock input Y5s target_mem out events cap base Yalc T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import GasLimit.
Import Submission.
Import Qmo.
End QdwZ.
Module Qdwa.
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
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Opaque evaluate.
Definition YlnO(x:varname):exp 64:=Op asm.Add[Var Local x;panLang.Const(n2w 1)].
Definition is_inc(x:varname)(e:exp 64):bool:=match e with|Op asm.Add[Var Local y;panLang.Const k]=>bool_decide(x=y) &&bool_decide(k=n2w 1) |_=>false end.
Lemma YlnP x e:is_inc x e=true ->e=YlnO x.
Proof.
unfold is_inc;destruct e;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold YlnO;congruence.
Qed.
Fixpoint walk(x:varname)(p:prog 64)(i:bool):option bool:=match p with|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i|Assign Local y e=>if bool_decide(x=y)then if i then None else if is_inc x e then Some true else None else Some i|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end|_=>None end.
Section Offset.
Variable offset:N.
Hypothesis small:offset=0 \/offset=1 \/offset=2 \/offset=3 \/offset=4.
Definition at_bit {F} x i(st0:state 64 F):=FLOOKUP(locals st0)x=Some(Val(Word(n2w(if i:bool then offset+1 else offset)))).
Lemma advance {F} x p(st0 t:state 64 F)i j:walk x p i=Some j ->at_bit x i st0 ->evaluate(p,st0)=(None,t)->at_bit x j t.
Proof.
revert st0 t i j;induction p;intros st0 t i j W A E;cbn[walk]in W;try discriminate W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(bool_decide(x=m))eqn:D;[discriminate|assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate)].
destruct(eval st0 e)as[v|];[destruct(bool_decide(s=shape_of v))|];try discriminate E.
destruct(evaluate(p,_))as[r u]eqn:R. injection E as B<-;subst r.
assert(C:at_bit x i(set_locals(locals st0|+(m,v))st0)).
{ unfold at_bit;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A]. }
specialize(IHp _ _ _ _ W C R).
unfold at_bit;cbn[set_locals locals];destruct(FLOOKUP(locals st0)m);cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact IHp.
- destruct v;try discriminate W.
destruct(bool_decide(x=m))eqn:D.
+apply bool_decide_spec in D;subst m;destruct i;try discriminate W.
destruct(is_inc x e)eqn:L;[apply YlnP in L;subst e|discriminate W].
injection W as<-. unfold at_bit in A. cbn[YlnO eval extra.OPT_MMAP]in E;rewrite A in E.
assert(Step:((if is_valid_value st0 Local x(Val(Word(n2w(offset+1))))then(None,set_kvar Local x(Val(Word(n2w(offset+1))))st0)else(Some(@panSem.Error 64),st0))=(None,t)))by(destruct small as[H0|[H0|[H0|[H0|H0]]]];rewrite H0 in E|- *;exact E).
clear E;rename Step into E.
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate);injection W as<-.
destruct(eval st0 e);[destruct(is_valid_value _ _ _ _)|];try discriminate E.
injection E as<-;unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
- destruct(walk x p1 i)eqn:B;[|discriminate W].
destruct(evaluate(p1,st0))as[[r|]u]eqn:R;[discriminate E|].
exact(IHp2 _ _ _ _ W(IHp1 _ _ _ _ B A R)E).
Qed.
End Offset.
End Qdwa.
Module Qdwb.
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
Import Qap Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import QdwJ QdOf.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YF p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import Qdwa.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOf.guest_allow f,QdOf.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 18.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qdwb.
Module Qdwc.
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
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128) |_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) -> (plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite<-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds(s t:state 64 F)c:evaluate_decls s ds=Some t ->evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End Qdwc.
Module Qdwd.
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
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwc.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\ source_work bare(mark n p)(painted s k)=source_work YF p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YF p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\ source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite YaW;cbn[work_layer];rewrite T,<-YaW,B.
change(YiW 0(Yog(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qdwd.
Module Qdwe.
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
Import Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwc Qdwd.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\ source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !YaW;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !YaW;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaW,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaW,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\ source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\ source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaW;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+injection E as<- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\ source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\ source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in*;rewrite N.sub_0_r in*;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+destruct(paid_prefix n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+pose proof(many_run(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End Qdwe.
Module Qdwf.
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
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwe Qdwc Qdwd.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F): (n<=5)%nat ->advances n p(dec_clock s) -> (forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaW;cbn[work_layer];unfold Yan;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!YaW.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[YkU];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qdwf.
Module Qdwg.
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
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwc Qdwd.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !YaW;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End Qdwg.
Module Qdwh.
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
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwc Qdwd.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaW;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!YaW,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!YaW,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaW,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaW,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F): (forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!YaW,W]].
Qed.
End Marked.
End Qdwh.
Module Qdwi.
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
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdwJ Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwc Qdwd Qdwf.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];unfold Yhk;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=242)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as<- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in*.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as<- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaW;cbn[work_layer];unfold Yhk;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=242)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in*;try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with|-context[negb ?b]=>destruct(negb b);[injection E as<- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End Qdwi.
Module Qdwj.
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
Import Qap Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qdwb QbY.
Local Open Scope fmap_scope.
Import Qdwc Qdwd Qdwf Qdwg Qdwh Qdwi.
Local Opaque orig_table shadow_table bare YF evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End Qdwj.
Module Qdwk.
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
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I QdwJ.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YV1 r out ->semantics s(strlit "main") <>Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as<- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact Yaki|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qdwk.
Module Qdwl.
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
Import Qa4H QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4I QdwJ.
Import panProps.
Import Qdwk.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\ evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial:=set_structs[] (sourceInitialState input))in*.
assert(start_rel:pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\ evaluate(entry_call,set_clock cap s0)=(res,t) /\ YV1 res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->YakZ k(sourceInitialState input) (strlit "main")early=YakZ(SUC k) (Yakg input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yakf k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\ evaluate_decls(set_structs ctx(Yakg input mem ls))later=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YV1 r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:YakZ cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold YakZ;rewrite early_context,D. unfold YakY;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(Yakk _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qdwl.
Module Qdwm.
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
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Import Qdwa Qdwb QPl.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIS _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 9 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 9 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 9 q else 0 else 0|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with|Seq x _=>bonus x st|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 9 q+second e q st else 0|_=>0 end|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->credit 9 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 9 p1+ (if doubles x p1 then 3*award 9 p1 else 0) <=award 9 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 9 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 9 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.
Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_&&_)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 9 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qdwm.
Module Qdwn.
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
Import Qe3 QaR QaA.
Open Scope N_scope.
Import ZArith.
Import Qdwb.
Local Opaque evaluate.
Import Qdwm.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 9 a5 p))<=balance)%Z/\ (fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\ (forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end; (split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YE1 q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer charge lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yan in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 9 p=0%Z \/ (r=None/\ (award 9 p<=snd(fst(flows 9 a5 p))-9)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)9);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[YkU]in W;try solve[injection W as<-;assert(award 9 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold Yhk in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold Yhk in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=env defs ->source_work charge p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(Ybr charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qdwn.
Module Qdwo.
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
Import Qe3 QaR.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qdwb QdwJ.
Lemma allowance_ok:List.forallb(ok 9 a5)(functions shadow)=true/\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb(ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End Qdwo.
Module Qdwp.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3h Qky QaA Qap QG Qmo.
Open Scope N_scope.
Import ZArith.
Import QdO7 Qgr QdOf QdOg.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QdwJ Qdwc Qdwd Qdwj Qdwl Qdwb Qdwn Qdwo.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+15)/9.
Lemma dominates p:bare p<=YF p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:YajL input out budget ->Yknc input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaD YF entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qdwn.priced_work_clock _ unmarked_ok YF dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold Qdwn.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qdwm.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
Theorem YlnQ input out events budget:sourceBehaviour input=Terminate out events ->YajL input out budget ->shadow_run input out events(budget_ticks budget).
Proof.
intros src bounded;destruct(Ya1o _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(YaD YF entry_call(panSem.set_clock k s))as[n W].
pose proof(bounded _ _ _ _ _ _ S D E O W)as Price.
rewrite guest_ast_structs_empty in S;injection S as<-.
rewrite<-source_declarations_evaluation in D.
assert(M:panSem.code(panSem.set_clock k s)=orig_table)by exact(evaluate_decls_functions _ _ s D).
assert(ok:r<>Some panSem.TimeOut)by(intros ->;exact O).
destruct(marked_runs 0%nat entry_call(panSem.set_clock k s)ltac:(lia)r t(400*k)0 eq_refl M E ltac:(intros ->;exact O)ok ltac:(change(400*k+0+0<=400*k);lia))as(l&_&R&G).
rewrite W in G.
set(u:=panSem.set_code shadow_table s).
change(panSem.evaluate(entry_call,panSem.set_clock(400*k)u)=(r,painted t l))in R.
change(source_work bare entry_call(panSem.set_clock(400*k)u)=Some n)in G.
pose proof(Qdwn.priced_work_clock _(proj1 allowance_ok)bare(fun _=>N.le_refl _)entry_call(panSem.set_clock(400*k)u)n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold Qdwn.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[Qdwm.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock]in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock(400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _(b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t(b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End Qdwp.
Module Qdwq.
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
Import Qa4H.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa4I Qa4J.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import QdwJ Qdwk Qdwl QdwY.
Lemma YlnR:QdwJ.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl QdwJ.down). Qed.
Lemma YlnS:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque QdwJ.down early.
Theorem YlnT input mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (YlnH input mem))=(res,u) /\ Yakm res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price. destruct(local_globals_run input mem FEMPTY out events cap M price)as(ctx&st&r&final&C&D&E&O&obs).
destruct(Yako(SUC cap) (Yakg input mem FEMPTY) (YlnH input mem)later(strlit "main")ctx st r final out)as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold YlnH;cbn[code set_code];rewrite YlnR;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact YlnS.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End Qdwq.
Module Qdwr.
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
Import QN QT QQ QaP Qad QJ QaT Qke QbX Qas QaEw QhS Qbu Qap Qab Qko.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw2 QdsP QdsQ QdsR QdsU Qes Qbu QJ Qad.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->blocks s<=31457280)->Yb0 root start Yhf b ->let g:=fst Yams in let c:=YF(While g Yhf)in Yb0 root start(While g Yhf) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnU YF g Yhf(fun st k=>mapped st/\ reached root start(While g Yhf)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhf(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEU Yhf eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlgS(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma YlnU {F}(s:state 64 F):Y7 s ->blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,Yru;rewrite Ph;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n h)(w2n Yy))High).
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n Yy)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End Qdwr.
Module Qdws.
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
Import QT Qbe Qap QN QbP QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw2 QuM QyD Qdwr QdsR QdsQ.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YF(While g body)+row)*31457281).
Definition ridge_work(update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(Y2r update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YiW Yog YyJ option_map].
f_equal;repeat match goal with|-context[YF ?p]=>let n:=eval vm_compute in(YF p)in change(YF p)with n end;unfold ridge_work;lia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b: (forall s,reached root start ridge s->blocks s<=31457280)->Yb0 root start Yhf b ->reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yhf Y2r ridge_extra Yamv guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest: (forall s,reached root start ridge s->blocks s<=31457280)->Yb0 root start(Yh guestFn_mpt_set)update ->Yb0 root start(Yh guestFn_mpt_root)digest ->Yb0 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9d _ _ _ _ U R)as Env.
apply(YVI root start(ridge_extra(340+update))(Y2r update digest)Env); [apply ridge_loop;[exact Lim|];exact(YND root start _ _ Env Yhf _(YSo _) (Yc9g update digest))|exact(ridge_reflects update digest)].
Qed.
End Qdws.
Module Qdwt.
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
Import QaR Qe3 QaA QbY QT QN QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QdJD QbX QJ Qjf QcO Qgr QdJE QyA QBw QdPi QdKD QyD QfV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw QcH Qb6 Qdq Qdwr Qdws QdsR.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;refine(Ybn _ _ _(Yae _ _(Yae _ _ Ygi YcE) (Yae _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(Un&P).
intros st At;exact(YlnU _(YlgO _ _ 0 M B Un P(N.le_0_l _)At)). Qed.
Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_layers:=(strlit "compute_requests_hash",Qdw1.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match YmK(over header_layers)2(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:YmK(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(Ykb4 _ _ _ _ payload_checked).
refine(YRa _ _ _ _ _ _ _ QdJE.requests_decl(Ybn _ _ _ Ygi)).
2:{ intros input ctxt s0 k _;apply YdP;exact(Qdw1.requests_hash_work _). }
refine(YRa _ _ _ _ _ _ _ requests_known(Ybn _ _ _ Ygi)).
2:{ intros input ctxt s0 k _;apply YdP;exact(Ykb1 _ _ _ _(Ykb7 _)requests_checked). }
refine(YRa _ _ _ _ _ _ _ YkvX(Ybn _ _ _ Ygi)).
2:{ intros input ctxt s0 k _;apply YdP;exact(YkvW _). }
exact(YRa _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End Qdwt.
Module Qdwu.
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
Import QN QT QU QQ QaP Qad QJ QaT Qke QbX Qas QaEw QhS Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw2 QdsP QdsQ QdsR QdsU Qes QJ Qad QhI QdB QcZ Qahj Qas.
Definition left {F}(s:state 64 F):=Ya0G s(strlit "n")-Ya0G s(strlit "i").
Definition balance {F}(s:state 64 F):=N.min 10485760(N.min(blocks s) (left s)).
Lemma YlnV {F} (start s u:state 64 F)v:mapped s ->Y7 s ->YdXg start s ->eval s(fst Yams)=Some(ValWord v)->v<>n2w 0 ->evaluate(Yhf,dec_clock s)=(None,u)->balance u<balance s.
Proof.
intros M A(h&arr&n&H&Tree&Arr&Nn&Small&Space&_)G Nz B.
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yamu(dec_clock s)u M B)as(w&Ad&Inside).
unfold Yamt in Ad;rewrite(Yvc(dec_clock s)_ _ _ _ 16 Arr I)in Ad;injection Ad as<-.
destruct A as(hp&fp&sp& (Ph&_) &_&High&_).
destruct Tree as(p&root&live&kinds& (out&dst&sec&Hp&_&_&Room&_) &_).
rewrite Ph in Hp;injection Hp as<-.
change(w2n hp<=2952790016)in High.
assert(Addr:2701131776<=w2n arr+w2n i*16).
{ destruct Inside as(L&_);change(2701131776<=w2n(YgW arr i 16))in L.
unfold YgW in L;rewrite<-(n2w_w2n arr),<-(n2w_w2n i),word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia);exact L. }
assert(Width:blocks s=(2952790016-w2n hp+7)/8).
{ unfold blocks,lift,Yru;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High);destruct(N.ltb_spec 2952790016(2952790016-w2n hp));[lia|rewrite N.add_0_r;reflexivity]. }
pose proof(YhZ(strlit "n")Yhf 0 eq_refl(dec_clock s)_ Nn)as Fixed.
pose proof(YhZ(strlit "i")Yhf 1 eq_refl(dec_clock s)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
assert(L:left s=n-w2n i/\ left u=n-(w2n i+1)).
{ unfold left;rewrite(Ya0I _ _ _ Nn),(Ya0I _ _ _ I),(Ya0I _ _ _ Fixed),(Ya0I _ _ _ Step).
replace(i+n2w 1)%w with(n2w(w2n i+1):word 64)by(rewrite<-word_add_n2w,n2w_w2n;reflexivity);repeat rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);split;reflexivity. }
pose proof(YlgS(dec_clock s)u M B)as Drop;change(blocks u<blocks s)in Drop.
unfold balance;lia.
Qed.
End Qdwu.
Module Qdwv.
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
Import QN QT QQ QaP QJ QaT Qke QbX Qas QaEw QhS Qbu Qap Qab Qko.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw2 QdsP QdsR Qbu QJ Qdwu Qahj Qas.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->Y7 s/\YdXg start s)->Yb0 root start Yhf b ->let g:=fst Yams in let c:=YF(While g Yhf)in Yb0 root start(While g Yhf) (c+(c+b)*(1+10485760)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(YnU YF g Yhf(fun st k=>mapped st/\ reached root start(While g Yhf)st/\ k=rank st)b); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhf(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEU Yhf eq_refl _ _ B).
- exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as[Arena Live];exact(YlnV start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End Qdwv.
Module Qdww.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaA QbY QaR.
Open Scope N_scope.
  Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price last(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut -> (forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>last end) /\ match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=last+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaD charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);destruct(YaD charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdww.
Module Qdwx.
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
Import QN QT QQ QaP QJ QaT Qke QbX Qas QaEw QhS QaA Qap Qab Qko.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qw2 QdsP QdsR QJ Qdwu Qahj Qas Qdww.
Definition YlnW {F} root(start:state 64 F)b:=forall s u v j,reached root start ridge s ->mapped s ->Y7 s ->YdXg start s ->eval s(fst Yams)=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(Yhf,dec_clock s)=(None,u) ->source_work YF Yhf(dec_clock s)=Some j ->j<=b.
Theorem ridge_return_budget {F} root(start:state 64 F)b last:YlnW root start b ->(forall s,reached root start ridge s->Y7 s/\YdXg start s)->Yb0 root start Yhf last ->let g:=fst Yams in let c:=YF(While g Yhf)in Yb0 root start(While g Yhf) (last+c+(c+b)*(1+10485760)).
Proof.
intros Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YF g Yhf(fun st k=>mapped st/\ reached root start(While g Yhf)st/\ k=rank st)b last); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yhf(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YEU Yhf eq_refl _ _ B).
- destruct(Limit st At)as[Arena Live];split;[intros j;exact(Cheap st u v j At Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlnV start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End Qdwx.
Module Qdwy.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import Qf8 QyZ QaP Qqd QaKJ QaCj Qcm QaSo.
  Definition YlnX:N:=251657520.
Lemma YlnY n:n<=YlnX ->n<=heapEnd.
Proof. intro H;eapply N.le_trans;[exact H|vm_compute;discriminate]. Qed.
Definition indexed_cache_nodes(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=YlnX|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Theorem indexed_branch_input {F}(s:state 64 F)h hp kinds live node:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->holds(YR2 h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->YkV(memory s)node i<>node) ->Yb5 s Yc2 Yc1 YG ->YbKD s node hp Yc2 Yc1.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YDD]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YmE h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=YcX(kinds c) /\w2n c+YcX(kinds c)<=w2n hp/\w2n h+16<=w2n c)by(intros c H;auto using YkH).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[YcX]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDM s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact(YlnY _ Len)|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold YbeB;lia].
Qed.
End Qdwy.
Module Qdwz.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters SourceSemantics.
Import QaSo QyZ QaP Qa8z QaDF Qcm QFQ Qdwy QaSp.
Theorem indexed_extension_input {F}(s:state 64 F)(h hp:word64)kinds live node child:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->Yb5 s Yc2 Yc1 YG ->YbK6 s node hp Yc2 Yc1.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YDD]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Tight);pose proof(YlnY _ Tight)as Len;clear Tight.
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[YcX]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YkH(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(YbhX s node child hp Yc2 Yc1).
- unfold YbhW;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y5l.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yo by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End Qdwz.
Module Qdx0.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import Parameters.
Import QaSo QaSp QaSq Qf8 QyZ QaP Qcm QPO Qrm Qdwy Qdwz QaSr.
Definition indexed_node_data {F}(s:state 64 F)h live kinds:=holds(YR2 h kinds live)(memory s) /\holds(indexed_cache_nodes live)(memory s) /\YceN s live kinds.
Theorem indexed_node_begin {F}(s:state 64 F)h hp live kinds node:mapped s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->Yb5 s Yc2 Yc1 YG ->Y4S s node hp.
Proof.
intros M Pool(V&Cache&Edges)In Low Cap Layout;destruct Pool as(o&d&sec&Heap&_&_&Room&_&_&High&_&Blocks&Graph&_).
pose proof(Edges node In)as E;destruct(kinds node)eqn:K.
- contradiction.
- left;exact(YcdV s h hp live kinds node M Blocks ltac:(lia)Graph V In K).
- right;exists Yc2,Yc1;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcX]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(YceM s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(indexed_extension_input s h hp kinds live node c M Low Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc2,Yc1;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcX]in Size;lia.
+exact(indexed_branch_input s h hp kinds live node M Low Cap High Blocks Graph V Cache In K E Layout).
Qed.
End Qdx0.
Module Qdx1.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo.
Import QaSr Qrm QaDM QPO QyZ Qas Qcm QD9 Qdx0 QaT0.
Theorem resume_indexed_frame {F}(s:state 64 F)h hp fp sp fr node live kinds:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->YKH s fr node hp live kinds ->YJI s fr node.
Proof.
intros M Ap Ord Pool Typed In Layout Saved;pose proof Pool as(out&dst&sec&_&_&_&_&Work&_&_&_&_&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YKH in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply Ybhp;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qdx1.
Module Qdx2.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import alignment.
Import QPO QaSr QyZ QaSs Qf8 QaSo QaP QaL1 Q6N Q4t Qqd QAd Qae Qk2 Qdx0 Qdwy QaSt.
Theorem frame_indexed_pool {F}(s t:state 64 F)h hp next live kinds:Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n next ->Yn t next -> (forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydo t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros(out&dst&sec&Hp&Hash&Idx&Room&WS&DS&Above&Sec&Blocks&Graph&Paths&High) (Values&Cache&Edges)Al Grow Next Gl Dom Be Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
assert(H:forall n,live n ->Yua(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;apply Field;[exact I|destruct K as[->| ->];cbn[YcX];lia]. }
split.
- exists out,dst,sec;split;[exact Next|rewrite !Gl by auto].
split;[exact Hash|split;[exact Idx|split;[lia|split;[exact WS|split;[exact DS|split;[exact Above|]]]]]].
split;[rewrite Old;[exact Sec|rewrite Yo by lia;lia]|split].
+split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)].
+split;[exact(holds_local(Yk8 kinds live) (memory s) (memory t)G Graph)|split].
*intros n I K;destruct(Paths n I K)as(key&len&P&L&V&Away);exists key,len.
rewrite !H by(assumption||auto);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct V as[Z|(Fit&Bytes)];[left;exact Z|right;split;[lia|]].
assert(Nib:forall a,YLG key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(YcF6 key len(w2n hp)a Fit Limit Cell);apply Old.
assert(A:aligned 3 a)by(destruct Cell as(i&_& ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,A;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in A;lia. }
pose proof(holds_local(YcF4(memaddrs s)(be s)key(w2n len))_ _ Nib Bytes)as Fm.
intros i I0;destruct(Fm i I0)as(w&W&Small);exists w;split;[unfold YhU;rewrite Dom,Be;exact W|exact Small].
*intros n I K key len P L;rewrite H in P,L by(assumption||auto);exact(High n I K key len P L).
- split.
+apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact Values];intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
+split.
*apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkH(kinds n));lia].
*intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
-- rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
-- intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qdx2.
Module Qdx3.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import Parameters.
Import QaSt QaTH Qs0 QaSr QPO Qas Qcm Qrm QnC QoH QaDQ Qa2 ProtectedGlobal QaN QD9.
Import Qdx2 Qdx0 QaTJ.
Theorem push_indexed_pool {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp frames ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "child")node ->evaluate(YNo,s)=(None,t) ->exists q next,Yk4 t q(q::frames) /\memory t(q+n2w 8)%w=Word node/\YJI t q node/\ w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena Ordered Stack Pool Typed In Lay Child Run.
pose proof Pool as(out&dst&sec&H&_&_&_&Work&_).
pose proof Ordered as(_&Cap&Lo&Order&Upper&Al&_);pose proof Arena as(Hp&Fp&Sp).
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
destruct(Ycew s t hp fp sp frames node M Arena Ordered Stack Child(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay)Run)as(Packed&Nd&Data).
pose proof Stack as(_&_&Top&Links).
destruct(YbFn s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(Ybi1 YNo s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 12)YNo=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbP k _(YbL k 12)YNo Check s t None(proj1 M)Run). }
destruct(frame_indexed_pool s t h hp next live kinds Pool Typed Al(proj1 Grow)Next Gl Dom Be(fun a B=>Old a(or_introl B)))as(P&D).
eexists;exists next;split;[exact Packed|split;[exact Nd|split;[exact Data|split;[exact Grow|auto]]]].
Qed.
End Qdx3.
Module Qdx4.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import Parameters.
Import QaTI QaTJ QaTE QaTC QaTB QaSr QPO Qas QnC Qae Qcm QyZ QD9 QaSc QoH QaTH QjM Qdx3 Qdx0 QaTK.
Theorem push_waiting_frames {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp frames ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y2H s fr hp live kinds) ->evaluate(YNo,s)=(None,t) ->exists q next,Yk4 t q(q::frames) /\w2n hp<=w2n next<=w2n Yy/\ Ydo t h next live kinds/\indexed_node_data t h live kinds/\Y5p t(q::frames)next live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Lay Ch Wait Run.
pose proof Pool as(o&d&sec&_&_&_&Room&Work&_&_&_&Blocks&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold YgG in Work;pose proof(N.le_max_l(w2n YG)(w2n o+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YmH(kinds node))in Tag;subst k.
destruct(Ycex s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(lia)Run)as(heap&H&Data&Cur).
destruct(push_indexed_pool s t h hp fp sp live kinds frames node M Ap Ord Stack Pool Typed In Lay Ch Run)as(q&next&P&Nd&_&Grow&Pnext&TypedNext&W).
pose proof Pnext as(_&_&_&Np&_);unfold Yn in H;rewrite H in Np;injection Np as<-.
pose proof(Ycew s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Pact&_);pose proof(proj1 P)as Ptr;rewrite(proj1 Pact)in Ptr;injection Ptr as<-.
exists(YqK(n2w 48)sp),heap;split;[exact P|split;[exact Grow|split;[exact Pnext|split;[exact TypedNext|split;[|exact W]]]]].
pose proof P as(_&Lower&_&_&_&_&Tail);pose proof(YbFe _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycet s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply W;[left;exact Older|right;pose proof(Yce7 _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
End Qdx4.
Module Qdx5.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import Parameters.
Import QaT6 QaSo Qf8 QaSs QyZ QaP Qrm QaDG Qcm Qa8L Qae Qdwy QaT9.
Theorem finish_indexed_value_cache {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Yn s hp ->Yjl(w2n hp)live kinds ->holds(Yk8 kinds live)(memory s) -> (forall c,live c ->w2n YG<=w2n c) ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->holds(YR2 h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->evaluate(YzY,s)=(None,t) ->holds(YR2 h kinds live)(memory t) /\holds(indexed_cache_nodes live)(memory t).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Values Cache Run.
split.
- apply(holds_local _(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YceP _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply(Ycek s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit);try assumption;destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(Ybha s t fr node M Top Nd Data Run)as(buf&bytes&Ptr&Room&_&Len&_).
assert(Base:w2n YG<=w2n buf).
{ assert(E:hp=buf)by(pose proof H as Q;unfold Yn,Ya in Q;rewrite Q in Ptr;injection Ptr as E;exact E);rewrite<-E.
pose proof(High node In)as Hi;pose proof(proj1 Blocks node In)as Fit;lia. }
rewrite Len;change(w2n(n2w bytes:word64)<=YlnX);change(w2n Yy)with 2952790016 in Room;change(w2n YG)with 2701132496 in Base.
rewrite w2n_n2w,N.mod_small;[change YlnX with 251657520;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YkH(kinds n))as Size.
rewrite(Ycek s t hp live kinds fr node n 16 M H Blocks Graph High In Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia)Layout Top Nd Data Run);exact Old.
Qed.
End Qdx5.
Module Qdx6.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIo.
Import alignment.
Import QaT7 QaT8 QaT9 QaSx QPO QaSr Qrm Qa8L Qcm QyZ QD9 QaDQ Qa2 ProtectedGlobal QaN.
Import Qdx5 Qdx0 QaTA.
Theorem finish_indexed_pool {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJI s fr node ->evaluate(YzY,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros M(out&dst&sec&Hp&Out&Dst&Room&WS&DS&High&Sec&Blocks&Graph&Paths&Above) (Val&Cache&Edges)Al Cap In Layout Top Nd Data Run.
assert(Low:w2n YG<=w2n h)by(unfold YgG in WS;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(Ybi1 YzY s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Growth).
destruct(Ycel s t h hp next live kinds fr node M Hp Al(proj1 Growth)Blocks Graph Low High In Layout Top Nd Data Run Paths Above)as(P&A).
destruct(Ycem s t hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Run)as(G&E).
destruct(finish_indexed_value_cache s t h hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Val Cache Run)as(V&C).
assert(Addr:w2n(h+n2w 8)%w=w2n h+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(S:memory t(h+n2w 8)%w=Word sec).
{ rewrite<-Sec;apply(YceY s t hp live kinds fr node _ M Hp Blocks Graph In);try assumption;try lia.
intros(n&I&B);pose proof(High n I);lia. }
exists next;split;[exact Growth|split;[|exact(conj V(conj C(E Edges)))]].
exists out,dst,sec;split;[exact Next|split].
- rewrite(YbP(strlit "mpt_hash_scratch")_(YbL _ 12)YzY ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Out.
- split.
+rewrite(YbP(strlit "mpt_key_scratch")_(YbL _ 12)YzY ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Dst.
+assert(B:Yjl(w2n next)live kinds)by(split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]).
repeat first[assumption|split|lia].
Qed.
End Qdx6.
Module Qdx7.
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
Import QN QT QU QQ Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import alignment.
Import QaTA QaSc QaSr Qa8L QnC QPO Qrm Qcm QoH Qke QaSX Qdx6 Qdx0 QaTL.
Theorem pop_indexed_pool {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->YJI s fr node ->evaluate(YU8,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Yk4 t sp rest/\(forall a,Ycdw(w2n hdr)a ->memory t a=memory s a).
Proof.
intros M Packed Nd Pool Typed Al Cap In Below Layout Data Run.
assert(W:forall mid,evaluate(YzY,s)=(None,mid) ->forall a,List.In a(fr::rest) \/Ycdw(w2n hdr)a ->memory mid a=memory s a).
{ intros mid E;exact(Yce8 s mid h hp hdr live kinds node sp fr rest M Packed Nd Pool In Below Cap Layout Data E). }
destruct(YbHx s t sp fr rest(proj1 M)Packed(fun mid E a I=>W mid E a(or_introl I))Run)as(Stack&_).
destruct(Ya1 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(YzY,s)=(None,mid))in Fin.
destruct(finish_indexed_pool s mid h hp live kinds fr node M Pool Typed Al Cap In Layout(proj1(proj2(proj2 Packed)))Nd Data Fin)as(next&Grow&P&D).
destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
exists next;split;[exact Grow|split;[exact P|split;[exact D|split;[exact Stack|]]]].
intros a I;exact(W mid Fin a(or_intror I)).
Qed.
End Qdx7.
Module Qdx8.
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
Import QN QT QU QQ Qbb QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIo.
Import alignment.
Import QaTL QaTB QaSr QaSX QnC QPO Qrm Qcm QoH Qdx7 Qdx0 QaTM.
Theorem pop_waiting_frames {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->Yk4 s sp(fr::rest) ->Ya s(strlit "nd")node ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->YJI s fr node ->(forall p,List.In p rest ->Y2H s p hp live kinds) ->evaluate(YU8,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Yk4 t sp rest/\(forall a,Ycdw(w2n hdr)a ->memory t a=memory s a) /\ forall p,List.In p rest ->Y2H t p next live kinds.
Proof.
intros M Stack Nd Pool Typed Al Cap In Low Lay Data Rest Run.
destruct(pop_indexed_pool s t h hp hdr live kinds node sp fr rest M Stack Nd Pool Typed Al Cap In Low Lay Data Run)as(next&Grow&P&T&S&Keep).
exists next;split;[exact Grow|split;[exact P|split;[exact T|split;[exact S|split;[exact Keep|]]]]].
destruct(Ya1 _ _ _ _ Run)as(mid&Fin&Pop);destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
exact(Yceo s mid rest h hp next live kinds node fr M(proj1(proj2(proj2 Stack)))Nd Pool In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
End Qdx8.
Module Qdx9.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIo.
Import alignment.
Import Parameters.
Import QaSt Qa7s Qa8O QaSr QPO Qae QnC Qa2 ProtectedGlobal QaN.
Import Qdx2 Qdx0 QaTQ.
Theorem scan_indexed_pool {F}(s t:state 64 F)h hp sp live kinds fr rest:mapped s ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(YsT,s)=(None,t) ->Yk4 t sp(fr::rest) /\Ydo t h hp live kinds/\indexed_node_data t h live kinds/\ forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Typed Al Cap Run;pose proof Pool as(out&dst&sec&Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbFe _ _ _ Tail)as Room.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yo;unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbGc s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbP(strlit "heap_ptr")_(YbL _ 4)YsT(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 4)YsT=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbP k _(YbL k 4)YsT Check s t None(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(frame_indexed_pool s t h hp hp live kinds Pool Typed Al(N.le_refl _)Ht Gl Dom Be Old)as(P&D).
exact(conj(YbI3 s t sp fr rest(proj1 M)Stack Run)(conj P(conj D W))).
Qed.
End Qdx9.
Module QdxA.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import alignment.
Import Parameters.
Import QaTQ QaTU QaTS QaSy QaDN QaTO QaT0 Qa7s Qrg Qlx QdP QPO QyZ QaSr QnC Qdx9 Qdx0 QaTV.
Theorem scan_indexed_frame {F}(s t:state 64 F)h hp sp live kinds fr rest node i:mapped s ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmH(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKH s fr node hp live kinds ->evaluate(YsT,s)=(None,t) ->YKH t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ Ycf7 t live/\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur B Saved Run.
destruct(YcfB s t h hp live kinds node fr sp rest i M Pool Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(scan_indexed_pool s t h hp sp live kinds fr rest M Stack Pool Typed Al Cap Run)as(_&_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFe _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YKH in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YmH]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycf1 YbGe,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbGe,s)=(None,t))in Run.
cbv[YbGe YsT Yiw first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycea s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybhs;unfold Ybht in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
End QdxA.
Module QdxB.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo QaO.
Import Parameters.
Import QaTF QaTK QaTM QaTP QaTC QaTV QaTQ QaTB QaT0 QPO QaSr QnC Qas QoH Qa7s QyZ Qcm QaSX QtK QaN Qdx4 Qdx8 QdxA Qdx9 Qdx1 Qdx0 QaTW.
Theorem indexed_scan_and_decision {F}(s u t:state 64 F)h hp(hdr:word64)fp sp fr rest live kinds node i:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmH(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKH s fr node hp live kinds ->(forall p,List.In p rest ->Y2H s p hp live kinds) ->evaluate(YsT,s)=(None,u) ->evaluate(If Yb6X YNo YU8,u)=(None,t) ->exists frames ptr next,Yk4 t ptr frames/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Y5p t frames next live kinds/\forall a,Ycdw(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Below Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(Yceu s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&Old).
destruct(scan_indexed_pool s u h hp sp live kinds fr rest M Stack Pool Typed Al Cap Scan)as(Su&Pu&Tu&_).
destruct(scan_indexed_frame s u h hp sp live kinds fr rest node i M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof Pool as(_&_&_&_&_&_&Hroom&_).
pose proof(YI _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybf(strlit "nd")YsT eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbFa s u YsT _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YNo YU8,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(YU8,u)=(None,t))in Choice.
destruct(pop_waiting_frames u t h hp hdr live kinds node sp fr rest Mu Su Ndu Pu Tu Al Cap In Below Lu(resume_indexed_frame u h hp fp sp fr node live kinds Mu Au Ord Pu Tu In Lu Du)Wu Choice)as(next&Grow&P&T&S&W&Rest).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact T|split;[exact(Ycer t rest next live kinds Rest)|]]]].
intros a I;rewrite W by exact I;apply Old;destruct I;lia.
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YNo,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live).
pose proof(Ycf3 s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y2H u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFe _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(push_waiting_frames u t h hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Tu Live Lu Ch ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(q&next&S&Grow&P&T&Frames&W).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact T|split;[exact Frames|]]]].
intros a I;destruct I as(_&Small);rewrite W by(left;lia);apply Old;lia.
Qed.
End QdxB.
Module QdxC.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ QaIo.
Import QaTW QaTC QaSr Qlx QnC QPO QyZ Qcm Qas QaSX QaB Qa8K Qgn Qa8P QdxB Qdx0 QaTX.
Theorem indexed_encoding_row {F}(s t:state 64 F)h hp(hdr:word64)sp fr rest live kinds:mapped s ->Y7 s ->Yk4 s sp(fr::rest) ->Ydo s h hp live kinds ->indexed_node_data s h live kinds ->Y5p s(fr::rest)hp live kinds ->w2n hdr<=w2n h ->Yb5 s Yc2 Yc1 YG ->evaluate(Yiw,s)=(None,t) ->exists frames ptr next,Yk4 t ptr frames/\Ydo t h next live kinds/\indexed_node_data t h live kinds/\ Y5p t frames next live kinds/\forall a,Ycdw(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool Typed((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Below Lay Run.
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_);rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YyF s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdV _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=YmH(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(YmH(kinds node)))by(apply(YyF u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdV _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(YdV _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya1 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en Ybv fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(YmH(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:Yk4 en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(indexed_scan_and_decision en mid last h hp hdr fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool Typed In Below Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Ty&Walk&Older).
exists frames,nextptr,next;split;[repeat(apply YbI6;[discriminate|]);exact Final|].
exact(conj P(conj Ty(conj Walk Older))).
Qed.
End QdxC.
Module QdxD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT Qlx QJ Qiz.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import QaN.
Import Parameters.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIo.
Import Qaep QaTX QaTC QaT0 QaTV QaTQ QaTF QPO QaSr Qcm Qiz Qa7s Qrm QnC Qas Qgn QfY Qa8K QyZ QcT QQ QdxC Qdx1 QdxA Qdx9 Qdx0.
Import Qa2 ProtectedGlobal Qoz Qaet.
Import QaV QG Qlx QJ Qaez.
  Definition loop_inv {F}(s:state 64 F)h live kinds:=mapped s/\Y7 s/\ Yb5 s Yc2 Yc1 YG/\ exists sp frames hp,Yk4 s sp frames/\Ydo s h hp live kinds/\indexed_node_data s h live kinds/\ Y5p s frames hp live kinds.
Local Example back_checks2:Ywe mW mS/\Ywe mS mF/\Ywe mF mCh/\Ywe mCh mK/\Ywe mK mR/\Ywe mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeI mS QG.entry_call=[YdNm] /\YeI mF QG.entry_call=[YdNl] /\ YeI mCh QG.entry_call=[YdNk] /\YeI mK QG.entry_call=[k_dec] /\ YeI mR QG.entry_call=[Yiw] /\YeI mL QG.entry_call=[YQ0].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chain_finish_data {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdOO=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YsT,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Yk4 u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YJI u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YzJ]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YzJ]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)Ybv=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))Ybv)by exact(YeJ Ybv(YsT,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,Ybv in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[YzJ]in Top.
assert(Top0:Ya(dec_clock w)Ybv fr0)by exact Top.
pose proof(YyF _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YmH(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YmH(kinds n)))by(apply(YyF _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YmH(kinds n))))in Scan.
assert(K:Ya en Ybv fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YmH(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Yk4 en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(Yceu en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YzJ]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeJ(strlit "nd")(YsT,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)Yiw=true/\ call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)Yiw=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem loop_inv_step {F}(w u:state 64 F)h live kinds:loop_inv w h live kinds ->child_run YQ0 w YQ0 u ->loop_inv u h live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Typed&Frames)Edge.
destruct(YdNz w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdNz w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YzJ]in Top.
unfold Yi4,Yv8 in Eg;cbn[eval]in Eg;unfold Ya,Ybv in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(indexed_encoding_row(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)as(frames' &ptr&next&Pk' &Pool' &Typed' &Frames' &_).
destruct walk_sponge as(Cs&Cp).
split;[exact(YI _ _ _ _ Run Md)|split;[exact(YbGk(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb5 in*;rewrite(YbP _ _(YbL(strlit "keccak_st")8)Yiw Cs(dec_clock w)u _(proj1 Md)Run), (YbP _ _(YbL(strlit "keccak_pad")8)Yiw Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
End QdxD.
Module QdxE.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIo.
Import Parameters.
Import QaSr QPO ProtectedGlobal QJ.
Import Qdx0 QaTa.
Definition typed_encoding_root {F}(s:state 64 F)h node:=exists hp live kinds,Ydo s h hp live kinds/\indexed_node_data s h live kinds/\live node.
End QdxE.
Module QdxF.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QbQ QdW Qfc Qii Qf5 QnI QhL QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QhL Qrr QaY QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QbQ QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import Qad QbIX QaY Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import QN QT QU QQ QbQ Qb5 QaA.
Import List Lia Bool.
Import Qa82 Q0y Qad Qc8 Qdc6 Qdc5 QQz Qdc2 QdqV Qdwy.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YlnZ:N:=Eval vm_compute in sharp_steps YlnX.
Lemma Ylna n:n<=YlnX ->sharp_steps n<=YlnZ.
Proof.
intro H;change YlnZ with(sharp_steps YlnX);unfold sharp_steps.
apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.div_le_mono;[discriminate|exact H].
Qed.
Definition hash_body:=Yh guestFn_node_hash_cached.
Definition ref_body:=Yh guestFn_node_write_ref.
Print YlnZ.
Section Reference.
Context {F:Type}.
Implicit Types s t u v:state 64 F.
Local Abbreviation work:=(@Qb5.Ybr F).
Fixpoint leaves(p:prog 64):bool:=match p with Seq a q=>(leaves a||leaves q)%bool|panLang.Return _=>true|Raise _ _=>true|_=>false end.
Lemma leaves_sound:forall p s u,leaves p=true ->evaluate(p,s)<>(None,u).
Proof.
fix IH 1;intros p s u L E;destruct p;try discriminate L.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]v]eqn:A;[discriminate E|].
cbn[leaves]in L;apply orb_true_iff in L as[L|L];[exact(IH p1 s v L A)|exact(IH p2 v u L E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Lemma passed s u g p:leaves p=true ->evaluate(If g p panLang.Skip,s)=(None,u) ->u=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|x|x y]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as ->;auto.
- exfalso;exact(leaves_sound _ _ _ L E).
Qed.
Lemma equal_guard s e x:eval s e=Some(ValWord x) ->eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->x<>n2w 0.
Proof.
intros A E Z;subst x;cbn[eval]in E;rewrite A in E;cbn in E;discriminate E.
Qed.
Local Ltac quiet M:=apply Qdc7.YlI1; [exact M|vm_compute;reflexivity].
Local Ltac chain s M a b:=refine(Qdc2.work_most s _ _ _(QQz.flat_seq s _ _ a b _ _)_); [|let u:=fresh "u" in let E:=fresh "E" in intros u E;pose proof(YI _ _ _ _ E M)as MapNext|vm_compute;discriminate].
Local Ltac choose s n:=refine(Qdc2.work_most s _ _ _(Qdc5.flat_if s _ _ _ n _ _)_); [intros w G Z|intros|vm_compute;discriminate].
Local Ltac copy32 s M:=refine(Qdc2.work_most s _ _ _(QQz.flat_seq s _ _ 1200 30 _ _)_); [refine(QdqV.short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate|intros y Y;quiet(YI _ _ _ _ Y M)|vm_compute;discriminate].
Lemma Ylnb:YaN QdqQ.YNf(strlit "mpt_fail")=Some 5.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylnc s e:mapped s ->work s(If(Cmp Equal(panLang.Load One(Op asm.Add[Var Local e;panLang.Const(n2w 8)]))(panLang.Const(n2w 0))) (Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 13)])panLang.Skip)200.
Proof.
intro M;choose s 50;[|quiet M].
refine(Qdc2.work_most _ _ _ _(QQz.flat_call s _ _ _ 5(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)s _ _ b l r 5 M Ylnb En).
Qed.
Definition fee n:=YlnZ+n.
Lemma Ylnd s node n:mapped s ->Ya s(strlit "node")node ->eval s(Yjt 16)=Some(ValWord n) ->w2n n<=YlnX ->work s hash_body(fee 3000).
Proof.
intros M Nd Ln Fit;unfold hash_body,guestFn_node_hash_cached;cbn[Yh body].
refine(Qdc2.work_most s _ _ _(Qdc6.YNp s _ _ _ _(fee 2800)_)_);[|vm_compute;discriminate].
intros c Ec;set(s0:=set_var _ c s);assert(M0:mapped s0)by exact M.
assert(N0:Ya s0(strlit "node")node)by exact Nd.
assert(L0:eval s0(Yjt 16)=Some(ValWord n))by(rewrite(YRB s s0 node 16 Nd N0 eq_refl eq_refl);exact Ln).
clearbody s0;clear Ec c.
chain s0 M0 100(fee 2600);[quiet M0|].
apply passed in E as(-> &_);[|reflexivity];clear MapNext.
chain s0 M0 200(fee 2300);[exact(Ylnc s0 _ M0)|].
apply YIu in E;[subst u|exact(proj1 M0)];clear MapNext.
refine(Qdc2.work_most s0 _ _ _(QQz.flat_bind s0 _ _ _ _ _ 100(fee 2000)_ _)_);[| |vm_compute;discriminate].
{ intros b l r En;exact(YlHk(strlit "alloc")s0 _ b l r 100(YPY F)M0 En). }
intros b l r v z En Run.
destruct(entered s0(strlit "alloc") [panLang.Const(n2w 32)]b l r _ _ _[ValWord(n2w 32)] (proj1 M0)alloc_known eq_refl En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e1:=x)in Run end.
assert(W1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(YdU e1 z(n2w 32)v(proj1 M0)W1 Run)as(p&_&_&_& -> &Mz&_).
pose proof(YI _ _ _ _ Run M0)as Mz1.
match goal with|-Qb5.Ybr ?st _ _=>set(s2:=st)end.
assert(M2:mapped s2)by exact Mz1.
assert(N2:Ya s2(strlit "node")node).
{ change(FLOOKUP(FUPDATE(locals s0)(strlit "h",ValWord p))(strlit "node")=Some(ValWord node)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact N0]. }
assert(L2:eval s2(Yjt 16)=Some(ValWord n)).
{ rewrite(YRB s0 s2 node 16 N0 N2);[exact L0|rewrite(proj2 M2),(proj2 M0);reflexivity|exact(f_equal(fun m=>m(node+n2w 16)%w)Mz)]. }
refine(Qdc2.work_most s2 _ _ _(QQz.flat_seq s2 _ _(fee 200)100(Qdc2.work_most s2 _ _ _(QQz.flat_call s2 _ _ _(fee 0) (or_intror eq_refl)_)_)_)_);[|vm_compute;discriminate| |vm_compute;discriminate].
{ intros b3 l3 r3 En3.
refine(YlHj(strlit "keccak256")_ s2 _ b3 l3 r3(fee 0) (keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
match type of Q with context[eval s2(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 16)]))]=>change(eval s2(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 16)])))with(eval s2(Yjt 16))in Q end.
rewrite L2 in Q.
destruct(eval s2 _)as[a1|]in Q;[|discriminate Q].
destruct(eval s2(Var Local(strlit "h")))as[a3|]in Q;[|discriminate Q].
injection Q as<-;unfold priced,sharp_price;pose proof(Ylna _ Fit)as Le.
assert(Fe:fee 0=YlnZ)by apply N.add_0_r;rewrite Fe;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H Le). }
intros u Eu;quiet(YI _ _ _ _ Eu M2).
Qed.
Lemma guard_reads s e:eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->exists x,eval s e=Some(ValWord x) /\x<>n2w 0.
Proof.
intros E;cbn[eval]in E;destruct(eval s e)as[[[x]|a|a b]|];try discriminate E.
exists x;split;[reflexivity|intros ->;cbn in E;discriminate E].
Qed.
Lemma Ylne s child tag y:Ya s(strlit "child")child ->memory s child=panSem.Word tag ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 0)]))=Some(ValWord y) ->y=tag.
Proof.
intros Ch Tag Y.
destruct(QdLG.loaded_word s(strlit "child")child 0 _ Y Ch)as(x&V&E).
change(memory s(child+n2w 0)%w=panSem.Word x)in E;rewrite(proj1 WORD_ADD_0),Tag in E;injection V as ->;injection E as E;symmetry;exact E.
Qed.
Lemma Ylnf s x a o y:Ya s x a ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const o]))=Some y ->memaddrs s(a+o)%w.
Proof.
intros A E;pose proof(Ybh s x a o A)as I.
unfold increment in I;set(e:=Op asm.Add[Var Local x;panLang.Const o])in*;clearbody e;cbn[eval]in E;rewrite I in E.
cbn[mem_load mem_load_f is_wf_shape ValWord]in E.
destruct(classical_dec(pred_set.IN(a+o)%w(memaddrs s)))as[D|D];[exact D|discriminate E].
Qed.
Lemma Ylng:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
  Definition Ylnh s:=forall child tag n,Ya s(strlit "child")child ->memory s child=panSem.Word tag ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n) ->child<>n2w 0 ->tag<>n2w 0 ->w2n n<=YlnX.
Lemma Ylni s child tag:mapped s ->Ya s(strlit "child")child ->memory s child=panSem.Word tag ->Ylnh s ->work s ref_body(fee 13000).
Proof.
intros M Ch Tag Short;unfold ref_body,guestFn_node_write_ref;cbn[Yh body].
chain s M 100(fee 12800);[quiet M|].
apply passed in E as(-> &G1);[|reflexivity];clear MapNext.
pose proof(equal_guard s(Var Local(strlit "child"))child Ch G1)as Nz.
chain s M 1600(fee 11000).
{ choose s 1500;[|quiet M].
chain s M 100 1300;[quiet M|].
copy32 u MapNext. }
apply passed in E as(-> &G2);[|reflexivity];clear MapNext.
chain s M 200(fee 10500);[exact(Ylnc s _ M)|].
apply YIu in E;[subst u|exact(proj1 M)];clear MapNext.
refine(Qdc2.work_most s _ _ _(Qdc6.YNp s _ _ _ _(fee 10300)_)_);[|vm_compute;discriminate].
intros rp R;refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(fee 10100)_)_);[|vm_compute;discriminate].
intros rl L.
destruct(Yhi _ _ _ L)as(n& ->).
change(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n))in L.
assert(Tz:tag<>n2w 0).
{ destruct(guard_reads s _ G2)as(y&Y&Ny);rewrite<-(Ylne s child tag y Ch Tag Y);exact Ny. }
pose proof(Short child tag n Ch Tag L Nz Tz)as Fit.
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Ce:Ya entry(strlit "child")child)by exact Ch.
assert(Le:eval entry(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n))by exact L.
chain entry Me 1500(fee 8000).
{ choose entry 1400;[|quiet Me].
destruct(QdqV.small entry w G Z)as(m&N&Bound).
chain entry Me 1200 100;[refine(QdqV.short entry _ _ _ m Me N Bound _);vm_compute;discriminate|quiet MapNext]. }
apply passed in E as(-> &_);[|reflexivity];clear MapNext.
refine(Qdc2.work_most _ _ _ _(QQz.flat_bind entry _ _ _ _ _(fee 3000)2000 _ _)_);[| |vm_compute;discriminate].
- intros b l r En.
destruct(entered entry(strlit "node_hash_cached") [Var Local(strlit "child")]b l r _ _ _[ValWord child] (proj1 Me)Ylng ltac:(cbn[extra.OPT_MMAP];change(eval entry(Var Local(strlit "child")))with(FLOOKUP(locals entry)(strlit "child"));rewrite Ce;reflexivity)En)as(-> & ->).
match goal with|-Qb5.Ybr ?st _ _=>set(callee:=st)end.
assert(Nc:Ya callee(strlit "node")child)by reflexivity.
refine(Ylnd callee child n Me Nc _ Fit).
destruct(QdLG.loaded_word entry(strlit "child")child 16 _ Le Ce)as(x&V&Cell).
change(memory s(child+n2w 16)%w=panSem.Word x)in Cell;injection V as ->.
refine(Qlf.Yeif callee _(child+n2w 16)%w x(Ybh callee _ _ _ Nc)_ Cell).
exact(Ylnf entry(strlit "child")child(n2w 16)_ Ce Le).
- intros b l r v z En Run.
match goal with|-Qb5.Ybr ?st _ _=>set(last:=st)end.
assert(Ml:mapped last)by exact(YI _ _ _ _ Run Me).
chain last Ml 100 1500;[quiet Ml|].
copy32 u MapNext.
Qed.
End Reference.
End QdxF.
Module QdxG.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import Qi2 ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Q6G.
Import alignment.
Import QaP QnV Q0y Qas Qa8Z Q6G QU Qa8a QaS Qa8b.
Import SourceSemantics.
Import QwY.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI QbP QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY Qap QbP QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import Qap QN QT QU QQ Qb5 QaA.
Import List Lia Bool.
Import Q0y Qdc5 QQz Qdc2 QdqV Qdwy.
Import Q6G QaS Qa8Z Qa8a Qa8b QwY QdxF.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylnj(child tag len:N->word 64):Prop:=forall i,i<16 ->child i<>n2w 0 ->tag i<>n2w 0 ->w2n(len i)<=YlnX.
Definition slot_fee:N:=fee 14000.
Definition Ylnk:N:=Eval vm_compute in 10+17*(slot_fee+10).
Section Loop.
Context {F:Type}.
Implicit Types s t u v:state 64 F.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma loop_rule s g p a b:(forall t r,evaluate(p,dec_clock s)=(r,t) ->YaBc r) -> (forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work(dec_clock s)p a/\forall u,evaluate(p,dec_clock s)=(None,u) ->work u(While g p)b) ->work s(While g p) (YF(While g p)+(a+b)).
Proof.
intros Plain Body r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ injection W as<-;apply N.add_le_mono_l,N.le_0_l. }
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|].
cbn[negb andb]in W;destruct(evaluate(p,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Body v eq_refl Nz)as(P&Q).
destruct(YaD YF p(dec_clock s))as[j J].
rewrite<-?YaW,J in W.
destruct res as[res|].
- pose proof(Plain _ _ eq_refl)as Bad.
destruct res;try contradiction;injection E as<- <-;pose proof(P _ _ _ B ltac:(first[discriminate|exact Nt])J)as Le;cbn[YkU YiW Yog YyJ option_map]in W;assert(Kq:k=YF(While g p)+(j+0))by congruence;rewrite Kq;lia.
- pose proof(P _ _ _ B ltac:(discriminate)J)as Le.
cbn[YkU]in W;destruct(YaD YF(While g p)u)as[h H];rewrite H in W.
pose proof(Q u eq_refl _ _ _ E Nt H)as Rest.
assert(Kq:k=YF(While g p)+(j+h))by(cbn[option_map YiW Yog YyJ]in W;congruence);rewrite Kq;lia.
Qed.
Lemma Ylnl s t r:evaluate(YbHJ,s)=(r,t) ->YaBc r.
Proof. exact(YuF YbHJ eq_refl s t r). Qed.
Lemma Ylnm:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(ref_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylnn s frame node child tag len i:mapped s ->YbJO frame node child tag len ->Ylnj child tag len ->holds frame(memory s) -> (forall k,k<16 ->ordinaryDomain(slot_address node k)) ->i<16 ->Ya s(strlit "node")node ->Ya s(strlit "j")(n2w i) ->work s YbHJ slot_fee.
Proof.
intros M Reads Short Own Table Small Nd J.
destruct(Reads _ Own i Small)as(Cell&Read).
pose proof(YbJJ s node i(child i)Nd J ltac:(rewrite(proj2 M);exact(Table i Small))Cell)as Ch.
refine(Qdc2.work_most s _ _ _(QQz.flat_bind s _ _ _ _ _(fee 13000)100 _ _)_);[| |vm_compute;discriminate].
- intros b l r En;pose proof En as(vs&Args&_).
lazymatch type of Args with extra.OPT_MMAP _[?a;?d]=_=>change a with YbJA in En,Args;set(out:=d)in En,Args;clearbody out end.
cbn[extra.OPT_MMAP]in Args;rewrite Ch in Args;destruct(eval s out)as[dst|]eqn:Dst;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval s)[YbJA;out]=Some[ValWord(child i);dst])by(cbn[extra.OPT_MMAP];rewrite Ch,Dst;reflexivity).
destruct(entered s(strlit "node_write_ref")_ b l r _ _ _ _(proj1 M)Ylnm A2 En)as(-> & ->).
match goal with|-Qb5.Ybr ?st _ _=>set(callee:=st)end.
assert(Cc:Ya callee(strlit "child")(child i))by reflexivity.
refine(Ylni callee(child i) (theWord(memory s(child i)))M Cc(YbJ8 _)_).
intros c g n Hc Tag Len Nz Tz;pose proof(eq_trans(eq_sym Cc)Hc)as Hd;injection Hd as<-;clear Hc.
change(memory s(child i)=panSem.Word g)in Tag.
destruct(Read Nz)as(Rt&Rl);rewrite Rt in Tag;injection Tag as<-;specialize(Rl Tz).
destruct(QdLG.loaded_word callee(strlit "child") (child i)16 _ Len Cc)as(x&V&Lc);injection V as<-.
change(memory s(child i+n2w 16)%w=panSem.Word n)in Lc;rewrite Rl in Lc;injection Lc as<-;exact(Short i Small Nz Tz).
- intros b l r v z En Run;apply Qdc7.YlI1;[exact(YI _ _ _ _ Run M)|vm_compute;reflexivity].
Qed.
Theorem loop_work s frame floor st pad node buf offset child tag len i: @YbJH F frame floor st pad node buf offset ->YbJO frame node child tag len ->Ylnj child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->Y7 s ->YbJF s floor st pad ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->Ya s YKQ(n2w(offset i)) ->work s YbHI((16-i)*(slot_fee+10)+10).
Proof.
intros Layout Reads Short Table;remember(16-i)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i Fuel M Arena Work Own Bound N B J O;change(work s(While write_guard YbHJ)(fuel*(slot_fee+10)+10)).
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ change write_guard with(Cmp asm.Less(Var Local(strlit "j"))(panLang.Const(n2w 16)):exp 64);cbn[eval lookup_kvar];rewrite J;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false/\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
assert(Fx:fuel=(16-(i+1))+1)by lia.
refine(Qdc2.work_most s _ _ _(loop_rule s _ _ slot_fee((16-(i+1))*(slot_fee+10)+10) (Ylnl _)_)_).
+intros w _ _;split;[exact(Ylnn(dec_clock s)frame node child tag len i M Reads Short Own Table Small N J)|].
intros u Step.
destruct(Layout(dec_clock s)i Small M Arena Work Own N B J)as(ch&Ch&Eq&Room&Apart&Perm).
destruct(YbJC(dec_clock s)u ch buf(offset i)i M B O J Ch Room Step)as(Ou&Ju&Au&Keep).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YbHJ eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybf(strlit "buf")YbHJ eq_refl _ _ _ Step Logic.I);exact B).
rewrite<-Eq in Ou.
exact(IH(16-(i+1))ltac:(lia)u(i+1)eq_refl(YI _ _ _ _ Step M) (Au Arena) (YbJG(dec_clock s)u floor st pad M Work Step) (Keep frame Apart Perm Own)ltac:(lia)Nu Bu Ju Ou).
+assert(Q:YF(While write_guard YbHJ)<=10)by(vm_compute;discriminate).
rewrite Fx;lia.
- refine(Qdc2.work_most s _ _ _(loop_rule s _ _ 0 0(Ylnl _)_)_).
+intros w Gw Nz;rewrite G in Gw;injection Gw as<-;contradiction.
+assert(Q:YF(While write_guard YbHJ)<=10)by(vm_compute;discriminate);lia.
Qed.
End Loop.
End QdxG.
Module QdxH.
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
Import QN QT QU QaN QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas QtE QbJ QbX QD8 Qbb QqB Q7Q Qa7w Q6R.
Import alignment.
Import Qa85 Qa7r Qo1 Qbw Q7Q QfW.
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
Import QN QT QU QaN QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas QtE QbJ QbX QD8 Qbb QqB Q7Q Qa7w Q6R.
Import alignment.
Import Qa85 QaP Qbw QnV Q0y Qas QU QaZ QaS.
Import SourceSemantics.
Import Q8H.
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
Import QN QT QU QaN QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas QtE QbJ QbX QD8 Qbb QqB Q7Q Qa7w Q6R.
Import alignment.
Import Qa85 QaP Qbw QnV Q0y Qas QU QaZ QaS.
Import SourceSemantics.
Import Q8H.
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
Import QN QT QU QaN QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QhP QfC Qas QtE QbJ QbX QD8 Qbb QqB Q7Q Qa7w Q6R.
Import alignment.
Import Qa85 QaP Qbw QnV Q0y Qas QU QaZ QaS.
Import SourceSemantics.
Import Q8H.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qap QN QT QU QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QbQ QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qaj Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import Qad QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import Qap QN QT QU QQ QbQ Qb5 QaA.
Import List Lia Bool.
Import Qax Q0y Qad Qdc6 Qdc5 QQz Qdc2 QdqV.
Import QaS.
Import Qa7r Qa85 Q6R Q8H QdxF QdxG.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition call_price f:=match YaN QdqQ.YNf f with Some n=>n|None=>0 end.
Definition length_price:N:=Eval vm_compute in call_price(strlit "rlp_list_header_len").
Definition header_price:N:=Eval vm_compute in call_price(strlit "rlp_encode_list_header").
Definition Ylno:N:=Eval vm_compute in call_price(strlit "rlp_encode_bytes").
Print length_price.
Print header_price.
Print Ylno.
Lemma Ylnp:YaN QdqQ.YNf(strlit "rlp_list_header_len")=Some length_price/\YaN QdqQ.YNf(strlit "rlp_encode_list_header")=Some header_price/\ YaN QdqQ.YNf(strlit "rlp_encode_bytes")=Some Ylno.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition after_header:=match buffer_tail with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
Definition choose:=match after_header with Seq p _=>p|_=>panLang.Skip end.
Definition publish:=match after_header with Seq _ p=>p|_=>panLang.Skip end.
Lemma tail_shape:buffer_tail=Seq YbHW(Dec(strlit "off")One(Var Local(strlit "hl"))(Seq choose publish)).
Proof. vm_compute;reflexivity. Qed.
Definition Ylhb:N:=Eval vm_compute in length_price+header_price+3000.
Section Prefix.
Context {F:Type}.
Implicit Types s t u v e:state 64 F.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma piece s p n:mapped s ->(match QdKD.cell_body QdqQ.YNf p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q;destruct(QdKD.cell_body QdqQ.YNf p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
intros r t k E Nt W;exact(N.le_trans _ _ _(QdKD.Ykb1 F _ _ _(QdqQ.Ylc2 F)P s r t k M E Nt W)Q).
Qed.
Definition chosen s e hp payload:Prop:=mapped e/\Y7 e/\be e=be s/\ (forall x w,x<>strlit "hl" ->x<>strlit "buf" ->x<>strlit "off" ->Ya s x w ->Ya e x w) /\ Ya e(strlit "buf")hp/\Ya e(strlit "off")(n2w(Ykz payload)) /\YdS s e(w2n hp)(Ykz payload) /\ forall st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->YbJF e(w2n hp+(Ykz payload+w2n payload))st pad.
Theorem Ylnq s hp fp sp payload T:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 -> (forall e,chosen s e hp payload ->w2n hp+(Ykz payload+w2n payload)<=w2n Yy ->work e choose T) ->work s YbGY(T+Ylhb).
Proof.
intros M P Ord Pay Size Next;destruct Ylnp as(P1&P2&_).
refine(Qdc2.work_most s _ _ _(QQz.flat_bind s _ _ _ _ _ length_price(T+(header_price+2500))_ _)_).
{ intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)s _ _ b l r _ M P1 En). }
2:{ change Ylhb with(length_price+header_price+3000).
match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros b l r v z En Measure;pose proof En as(args&A&Lk&_).
cbn[extra.OPT_MMAP eval]in A;change(eval s(Var Local YwL))with(FLOOKUP(locals s)(strlit "payload"))in A.
try change(lookup_kvar s Local YwL)with(FLOOKUP(locals s)(strlit "payload"))in A.
try change(FLOOKUP(locals s)YwL)with(FLOOKUP(locals s)(strlit "payload"))in A.
rewrite Pay in A;injection A as<-;rewrite(proj1 M)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk)as(w& [= <-] &Arg& ->).
assert(Pure:@Y3Z F(Yh guestFn_rlp_list_header_len)).
{ apply(YTs(arithmetic_function 4) (YtP 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals l(dec_clock s))z _(proj1 M)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbGz(set_locals l(dec_clock s))z payload v(proj1 M)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure M)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(_&_&BE&_).
match goal with|-Qb5.Ybr ?st _ _=>set(a:=st)end.
assert(Ma:mapped a)by exact Mz.
assert(Ha:Ya a(strlit "hl")(n2w(Ykz payload)))by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(La:forall x w,x<>strlit "hl" ->Ya s x w ->Ya a x w).
{ intros x y Ne H;unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|exact H]. }
assert(Pa:Ya a(strlit "payload")payload)by(apply La;[discriminate|exact Pay]).
assert(Ga:globals a=globals s)by exact Gl.
assert(Mma:memory a=memory s)by exact Mem.
assert(Bea:be a=be s)by exact BE.
clearbody a;clear Measure Mz Mem Gl BE Data z En Lk Arg l.
unfold YbEy.
refine(Qdc2.work_most a _ _ _(QQz.flat_bind a _ _ _ _ _ 100(T+(header_price+2000))_ _)_).
{ intros b l0 r0 En;exact(YlHk(strlit "alloc")a _ b l0 r0 100(YPY F)Ma En). }
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
set(bytes:=Ykz payload+w2n payload).
assert(Add:eval a YbEx=Some(ValWord(n2w bytes))).
{ unfold YbEx;cbn[eval extra.OPT_MMAP];try change(lookup_kvar a Local(strlit "hl"))with(FLOOKUP(locals a)(strlit "hl"));try change(lookup_kvar a Local(strlit "payload"))with(FLOOKUP(locals a)(strlit "payload"));rewrite Ha,Pa.
change(Some(@ValWord 64(n2w(Ykz payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
intros b l0 r0 v z En Alloc;pose proof En as(args&A&L&_).
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Ma)in L.
assert(P1a:YaH a hp fp sp)by(unfold YaH;rewrite Ga;exact P).
destruct(YAp _ _ _ _(dec_clock a)z hp fp sp _(proj1 Ma)P1a Ord L Alloc)as(-> &Space&Pz&Oz&Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YI _ _ _ _ Alloc Ma)as Mz.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L)as(m& [= <-] &Key& ->).
destruct(YdU(set_locals l0(dec_clock a))z(n2w bytes)_(proj1 Ma)Key Alloc)as(p&Gp&_&Limit&V&_&G).
injection V as<-.
assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbH5 payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
match goal with|-Qb5.Ybr ?st _ _=>set(c:=st)end.
assert(Mc:mapped c)by exact Mz.
assert(Gc:globals c=globals a|+ (strlit "heap_ptr",ValWord(Qad.Yac hp(n2w bytes))))by exact G.
assert(Ac:Y7 c)by(exists(Qad.Yac hp(n2w bytes)),fp,sp;split;assumption).
assert(Lc:forall x w,x<>strlit "buf" ->Ya a x w ->Ya c x w).
{ intros x y Ne H;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|exact H]. }
assert(Bc:Ya c(strlit "buf")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mmc:memory c=memory s)by(rewrite<-Mma;exact Mem).
assert(Bec:be c=be s)by(rewrite<-Bea;exact BE).
assert(Room:w2n hp+bytes<=w2n Yy)by lia.
clearbody c;clear Alloc Mz Mem G BE z En L Pz Key.
rewrite tail_shape.
assert(Hw:Ykz payload<=9)by(pose proof(YbH5 payload);lia).
refine(Qdc2.work_most c _ _ _(QQz.flat_seq c _ _(header_price+100) (T+1000)_ _)_);[| |lia].
{ refine(Qdc2.work_most c _ _ _(QQz.flat_call c _ _ _ header_price(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l1 r1 En;exact(QdqV.body_at _(QdqQ.Ylc2 F)c _ _ b l1 r1 _ Mc P2 En). }
intros u Header.
destruct(YbHX c u hp payload(proj1 Mc)Bc(Lc(strlit "payload")payload ltac:(discriminate)Pa)ltac:(change(w2n Yy)with 2952790016 in Room;change(dimword 64)with 18446744073709551616;lia)Header)as(Lu&Gu&HF).
pose proof(YI _ _ _ _ Header Mc)as Mu;pose proof(evaluate_invariants _ _ _ _ Header)as(_&_&BEu&_).
refine(Qdc2.work_most u _ _ _(Qdc6.YNp u _ _ _ _(T+800)_)_).
2:{ match goal with|-?a<=_=>idtac end;assert(Q:YF(Dec(strlit "off")One(Var Local(strlit "hl"))panLang.Skip:prog 64)<=100)by(vm_compute;discriminate).
match goal with|-?a+_<=_=>change a with(YF(Dec(strlit "off")One(Var Local(strlit "hl"))panLang.Skip:prog 64))end;lia. }
intros off Eo;change(FLOOKUP(locals u)(strlit "hl")=Some off)in Eo;rewrite Lu,(Lc(strlit "hl")_ ltac:(discriminate)Ha)in Eo;injection Eo as<-.
match goal with|-Qb5.Ybr ?st _ _=>set(e:=st)end.
assert(Me:mapped e)by exact Mu.
assert(Ch:chosen s e hp payload).
{ split;[exact Me|split;[apply(YbJV c e);[symmetry;exact Gu|exact Ac]|split;[rewrite<-Bec;exact BEu|]]].
split.
{ intros x y N1 N2 N3 H;unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|].
rewrite Lu;apply Lc;[exact N2|apply La;[exact N1|exact H]]. }
split;[unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Bc|].
split;[unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[intros x Hx;change(memory e x)with(memory u x);rewrite<-Mmc;exact(HF x Hx)|].
intros st pad St Pd;unfold YbJF;change(globals e)with(globals u);rewrite Gu,Gc.
split;[exists(Qad.Yac hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|split;[exact Space|exact Limit]]|rewrite !FLOOKUP_UPDATE,Ga;auto]. }
refine(Qdc2.work_most e _ _ _(QQz.flat_seq e _ _ T 100(Next e Ch Room)_)_);[|lia].
intros y Y;apply piece;[exact(YI _ _ _ _ Y Me)|vm_compute;reflexivity].
Qed.
End Prefix.
End QdxH.
Module QdxI.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q Q6G Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 Q6G QU QaS Qa8b.
Import SourceSemantics.
Import QwY Qa8c Qa8f Qa8j Qa7r Qa8K Qa8n QpA Qsr Qo1.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q Q6G Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 Q6G QU QaS Qa8b.
Import SourceSemantics.
Import QwY Qa8c Qa8f Qa8j.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q Q6G Qa81.
Import alignment.
Import Qa82 Qa7r Qo1 Q7Q.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q Q6G Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 Q6G QU QaS Qa8b.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q Q6G Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 Q6G QU QaS Qa8b.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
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
Import QN QT QU QaN QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QaO Qa7x Q7Q Q6G Qa81.
Import alignment.
Import QeT QaP QnV Q0y Qa8Y Qas Qa82 Q6G QU QaS Qa8b.
Import SourceSemantics.
Import QwY Qa8c Qa8f.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb QeT.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import QN QT QU QQ Qb5 QaA.
Import List Lia Bool.
Import Qa8Y Qa82 Q0y Qdc6 Qdc5 QQz Qdc2 QdqV.
Import Q6G QaS Qa8b QwY Qa8Y.
Import Qa7r QdxF QdxG.
Import Qa8o Qa8c Qa8n Qa8f QdxF QdxG QdxH.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition finish_code:=Yh guestFn__node_rlp_finish.
Definition finish_rest:=Seq(YzQ 2 YPk)(Seq(YzQ 3 YP3)YbGY).
Definition Ylnr n:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "fr");panLang.Const(n2w n)]).
Lemma Ylns:finish_code=Dec(strlit "k")One(Yjt 0)(Dec(strlit "payload")One(Ylnr 40)(Dec(strlit "cbuf")One(Ylnr 24)(Dec(strlit "clen")One(Ylnr 32)finish_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition Ylnt:N:=Eval vm_compute in match QdKD.cell_body QdqQ.YNf(Seq(YzQ 2 YPk)(YzQ 3 YP3))with Some n=>n|None=>0 end.
Print Ylnt.
Definition Ylnu:N:=Eval vm_compute in Ylnk+Ylno+Ylhb+2*Ylnt.
Definition branch_fee:N:=Eval vm_compute in Ylnk+Ylno+Ylhb+2*Ylnt+3000.
Print branch_fee.
Section Branch.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma Ylnv(e:state 64 F)frame floor st pad node buf offset child tag len: @YbJH F frame floor st pad node buf offset ->YbJO frame node child tag len ->Ylnj child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped e ->Y7 e ->YbJF e floor st pad ->holds frame(memory e) ->Ya e(strlit "k")(n2w 3) ->Ya e(strlit "node")node ->Ya e(strlit "buf")buf ->Ya e YKQ(n2w(offset 0)) ->work e choose(Ylnk+Ylno+1000).
Proof.
intros Layout Reads Short Table M A W Own K Nd B Off.
change choose with(If(Cmp NotEqual(Var Local(strlit "k"))(panLang.Const(n2w 3)))YbHR YbJW).
refine(Qdc2.work_most e _ _ _(Qdc5.flat_if e _ _ _(Ylnk+Ylno+800)_ _)_).
{ intros w G Z;exfalso;cbn[eval lookup_kvar]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as<-;apply Z;reflexivity. }
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros _ _ _;unfold YbJW.
refine(Qdc2.work_most e _ _ _(Qdc6.YNp e _ _ _ _(Ylnk+Ylno+600)_)_).
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros v V;cbn[eval]in V;injection V as<-.
match goal with|-Qb5.Ybr ?st _ _=>set(start:=st)end.
assert(Q:Ya start(strlit "node")node/\Ya start(strlit "buf")buf/\Ya start(strlit "j")(n2w 0) /\Ya start YKQ(n2w(offset 0))).
{ unfold start,Ya,YKQ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Q as(N1&B1&J1&O1).
refine(Qdc2.work_most start _ _ _(QQz.flat_seq start _ _ Ylnk(Ylno+500)_ _)_);[| |lia].
- refine(Qdc2.work_most start _ _ _(loop_work start frame floor st pad node buf offset child tag len 0 Layout Reads Short Table M A W Own ltac:(lia)N1 B1 J1 O1)_);vm_compute;discriminate.
- intros u U;apply piece;[exact(YI _ _ _ _ U M)|vm_compute;reflexivity].
Qed.
Theorem Ylnw(s:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf:let width:=YbJK child tag len in let sz:=YbJM width 0 16 in mapped s ->YaH s hp fp sp ->YbA hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+Yn7 vlen vf+9<dimword 64 ->eval s(Yjt 160)=Some(ValWord value) ->eval s(Yjt 168)=Some(ValWord vlen) ->Ype s value vlen vf -> (forall m,holds frame m ->forall a,YbJX node value vlen a ->m a=memory s a) ->Y5O frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJO frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (forall i,i<16 ->YVu(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->Ylnj child tag len ->work s finish_code branch_fee.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Short;set(count:=sz+Yn7 vlen vf).
rewrite Ylns.
refine(Qdc2.work_most _ _(Ylnu+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylnu+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 3))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylnu+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylnu+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylnu+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clen Eclen.
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YwL(n2w 0)).
{ unfold entry,Ya,YwL;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
unfold finish_rest.
refine(Qdc2.work_most entry _ _ _(QQz.flat_seq entry _ _(Ylnt+10) (Ylnk+Ylno+Ylhb+Ylnt+1100)_ _)_);[apply piece;[exact Me|vm_compute;reflexivity]| |vm_compute;discriminate].
intros m0 Ext.
rewrite evaluate_eqn in Ext;cbn[YzQ evaluate_body eval lookup_kvar]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,m0))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
refine(Qdc2.work_most entry _ _ _(QQz.flat_seq entry _ _(Ylnt+10) (Ylnk+Ylno+1000+Ylhb)_ _)_);[apply piece;[exact Me|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Scan.
rewrite evaluate_eqn in Scan;cbn[YzQ evaluate_body eval lookup_kvar]in Scan;rewrite Ke in Scan;change(evaluate(YP3,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s entry node i Node Ne);reflexivity).
pose proof(YbJn entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbJo entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybf(strlit "node")YP3 eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybf(strlit "k")YP3 eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yjt i)=eval s(Yjt i))by(intro;apply(YRB s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Ype mid value vlen vf)by(apply(Y3g s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YI _ _ _ _ Scan M)as Mm.
refine(Ylnq mid hp fp sp(n2w count) (Ylnk+Ylno+1000)Mm _ Ord Measured _ _);[unfold YaH;rewrite G;exact Ptrs|rewrite C;exact Small|].
intros e(Mc&Ar&Be&Keep&Bf&Of&Un&Wk)Room;rewrite C in Room.
set(hw:=Ykz(n2w count))in*.
specialize(Wk st pad ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg));rewrite C in Wk.
assert(Owned:holds frame(memory e)).
{ apply(holds_local frame(memory mid)(memory e));[intros a Live;apply Un;specialize(Outside a Live);lia|rewrite Mem;exact Own]. }
set(offset:=YbJM width hw).
assert(Layout:@YbJH F frame(w2n hp+(hw+count))st pad node hp offset).
{ apply(YbJQ frame(w2n hp+(hw+count))st pad node hp hw child tag len);try assumption.
- lia.
- apply YbJi;change(w2n hp+hw+sz<=w2n hp+(hw+count));unfold count;lia. }
apply(Ylnv e frame(w2n hp+(hw+count))st pad node hp offset child tag len Layout Reads Short Table Mc Ar Wk Owned); [apply Keep;[discriminate|discriminate|discriminate|exact Km]|apply Keep;[discriminate|discriminate|discriminate|exact Nm]|exact Bf|exact Of].
Qed.
End Branch.
End QdxI.
Module QdxJ.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 Q7Q QpA QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f Qa8v QpA.
Import Qa8K Qa7w QdqR.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f Qa8K QpA.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa82 Qa86 Q7Q.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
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
Import QN QT QU QaN QJ QbB Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB QP1 QaO Qa7y Qa7x Q7Q Qa7w Qa80 Qa81 Q7F.
Import alignment.
Import Qa86 QeT QaP QnV Q0y Qa8Y Qas Qa8Z Q7F Qa82 QU.
Import SourceSemantics.
Import Qa8c Qa8f.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb QeT.
Import Qaa Qad QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import QN QT QU QQ Qb5 QaA.
Import List Lia Bool.
Import Qa8Y Qa82 Q0y Qad Qdc6 Qdc5 QQz Qdc2 QdqV Qdwy.
Import Qa8Z Qa8Y.
Import QdxF QdxG.
Import Qa8c Qa8f QdxF QdxG QdxH.
Import Qa8K Qa81 Q7F Qa8p Qa82 Qa8v QdxF QdxG QdxH QdxI.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylnx:N:=Eval vm_compute in 2*Ylno+fee 16000.
Definition Ylny:N:=Eval vm_compute in Ylnx+Ylhb+2*Ylnt.
Definition Ylnz:N:=Eval vm_compute in Ylny+3000.
Print Ylnz.
Section Edge.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma Ylo0:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma encoded(s:state 64 F)dest source size dst ptr len first b ls rt v z:mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->Ype s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->QJ.entry_call s(strlit "rlp_encode_bytes") [dest;source;size]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YdS s z(w2n dst) (Yn7 len first).
Proof.
intros Map D P Nn First Room Size En Exec;destruct En as(vs&A&L&_).
cbn[extra.OPT_MMAP]in A;rewrite D,P,Nn in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Map),Ylo0 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "dst")dst/\Ya entry(strlit "src")ptr/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as(Dst&Src&Len).
assert(Obs:YbH8 entry(strlit "src")len first).
{ unfold YbH8,Ype in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite Src|];exact First. }
exact(proj2(YbHH entry z dst len first _ Map Dst Len Obs Room Size Exec)).
Qed.
Lemma after_shape:YbHR=DecCall(strlit "w")One(strlit "rlp_encode_bytes")[YbHL;Var Local(strlit "cbuf");Var Local(strlit "clen")](Seq(YbHM(strlit "w"))(If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w 1)))YbHQ YbJq)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylo1(s u:state 64 F) :evaluate(YbHM(strlit "w"),s)=(None,u) ->memory u=memory s/\forall x,x<>strlit "off" ->FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
intro E;destruct(YcZ _ _ _ _ E)as(v&_& ->);split;[reflexivity|].
intros x Nx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;apply Nx;symmetry;exact Bad|reflexivity].
Qed.
Lemma Ylo2(e:state 64 F)tag:tag<>3 ->tag<8 ->mapped e ->Ya e(strlit "k")(n2w tag) -> (tag=1 \/forall u,mapped u ->memaddrs u=memaddrs e ->(forall x,x<>strlit "off" ->x<>strlit "w" ->FLOOKUP(locals u)x=FLOOKUP(locals e)x) -> (forall b ls rt v z,QJ.entry_call e(strlit "rlp_encode_bytes") [YbHL;Var Local(strlit "cbuf");Var Local(strlit "clen")]b ls rt ->evaluate(b,set_locals ls(dec_clock e))=(Some(panSem.Return v),z) ->memory u=memory z ->work u YbJq(fee 14000))) ->work e choose Ylnx.
Proof.
intros N3 Small M K Ext;destruct Ylnp as(_&_&P3).
change choose with(If(Cmp NotEqual(Var Local(strlit "k"))(panLang.Const(n2w 3)))YbHR YbJW).
refine(Qdc2.work_most e _ _ _(Qdc5.flat_if e _ _ _(2*Ylno+fee 15800)_ _)_);[|intros w G Z;exfalso|vm_compute;discriminate].
2:{ cbn[eval lookup_kvar]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as G.
destruct(bool_decide((n2w tag:word 64)=n2w 3))eqn:B;[|subst w;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
apply bool_decide_spec in B;apply(f_equal w2n)in B;rewrite !w2n_n2w,!N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);contradiction. }
intros _ _ _;rewrite after_shape.
refine(Qdc2.work_most e _ _ _(QQz.flat_bind e _ _ _ _ _ Ylno(Ylno+fee 15500)_ _)_);[| |vm_compute;discriminate].
{ intros b l r En;exact(QdqV.body_at _(QdqQ.Ylc2 F)e _ _ b l r _ M P3 En). }
intros b l r v z En Run.
match goal with|-Qb5.Ybr ?st _ _=>set(c:=st)end.
assert(Mc:mapped c)by exact(YI _ _ _ _ Run M).
refine(Qdc2.work_most c _ _ _(QQz.flat_seq c _ _ 100(Ylno+fee 15000)_ _)_);[apply Qdc7.YlI1;[exact Mc|vm_compute;reflexivity]| |vm_compute;discriminate].
intros u Adv;pose proof(YI _ _ _ _ Adv Mc)as Mu;destruct(Ylo1 _ _ Adv)as(Mem&Loc).
assert(Lu:forall x,x<>strlit "off" ->x<>strlit "w" ->FLOOKUP(locals u)x=FLOOKUP(locals e)x).
{ intros x N1 N2;rewrite(Loc x N1);unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;apply N2;symmetry;exact Bad|reflexivity]. }
assert(Ku:Ya u(strlit "k")(n2w tag))by(unfold Ya;rewrite Lu by discriminate;exact K).
refine(Qdc2.work_most u _ _ _(Qdc5.flat_if u _ _ _(Ylno+fee 14500)_ _)_);[| |vm_compute;discriminate].
{ intros _ _ _;apply piece;[exact Mu|vm_compute;reflexivity]. }
intros w G Z;subst w;destruct Ext as[->|Ext].
{ exfalso;cbn[eval lookup_kvar]in G;rewrite Ku in G;cbn in G;discriminate G. }
refine(Qdc2.work_most u _ _ _(Ext u Mu _ Lu b l r v z En Run Mem)_);[rewrite(proj2 Mu),(proj2 M);reflexivity|vm_compute;discriminate].
Qed.
Lemma Ylo3(u:state 64 F)child tag len:mapped u ->eval u(Yjt 48)=Some(ValWord child) ->(child<>n2w 0 ->memory u child=panSem.Word tag) ->(child<>n2w 0 ->tag<>n2w 0 ->memory u(child+n2w 16)%w=panSem.Word len) -> (child<>n2w 0 ->tag<>n2w 0 ->w2n len<=YlnX) ->work u YbJq(fee 14000).
Proof.
intros M Ch Tag Len Short;rewrite actual_extension_ref.
refine(Qdc2.work_most u _ _ _(QQz.flat_bind u _ _ _ _ _(fee 13000)100 _ _)_);[| |vm_compute;discriminate].
- intros b l r En;pose proof En as(vs&Args&_).
cbn[extra.OPT_MMAP]in Args;rewrite Ch in Args;destruct(eval u YbHL)as[dst|]eqn:Dst;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Yjt 48;YbHL]=Some[ValWord child;dst])by(cbn[extra.OPT_MMAP];rewrite Ch,Dst;reflexivity).
destruct(entered u(strlit "node_write_ref")_ b l r _ _ _ _(proj1 M)Ylnm A2 En)as(-> & ->).
match goal with|-Qb5.Ybr ?st _ _=>set(callee:=st)end.
assert(Cc:Ya callee(strlit "child")child)by reflexivity.
refine(Ylni callee child(theWord(memory u child))M Cc(YbJ8 _)_).
intros c g n Hc Tg Ln Nz Tz;pose proof(eq_trans(eq_sym Cc)Hc)as Hd;injection Hd as<-;clear Hc.
change(memory u child=panSem.Word g)in Tg;rewrite(Tag Nz)in Tg;injection Tg as<-.
destruct(QdLG.loaded_word callee(strlit "child")child 16 _ Ln Cc)as(x&V&Lc);injection V as<-.
change(memory u(child+n2w 16)%w=panSem.Word n)in Lc;rewrite(Len Nz Tz)in Lc;injection Lc as<-;exact(Short Nz Tz).
- intros b l r v z En Run;apply Qdc7.YlI1;[exact(YI _ _ _ _ Run M)|vm_compute;reflexivity].
Qed.
Theorem Ylo4(s:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Yn7 clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ype s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yjt 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y5O frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->Yiy(cells frame)(Yn5(w2n st)200) ->Yiy(cells frame)(Yn5(w2n pad)136) -> (YVu child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=Yn7 clen cf+w2n(Y14 child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->(child<>n2w 0 ->tag<>n2w 0 ->w2n len<=YlnX) ->work s finish_code Ylnz.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Short.
rewrite Ylns.
refine(Qdc2.work_most _ _(Ylny+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 2))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vpay:pay=ValWord(n2w(Yn7 clen cf))).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40(n2w(Yn7 clen cf))pay);[|exact Initial|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
assert(Vcbuf:cbuf=ValWord compact).
{ lazymatch type of Ecbuf with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 24 compact cbuf);[|exact Compact|exact Ecbuf]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst cbuf.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clv Eclv.
assert(Vclv:clv=ValWord clen).
{ lazymatch type of Eclv with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 32 clen clv);[|exact Length|exact Eclv]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clv.
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Yn7 clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
unfold finish_rest.
refine(Qdc2.work_most _ _ _ _(QQz.flat_seq _ _ _(Ylnt+10) (Ylnx+Ylhb+Ylnt+1100)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Ext.
rewrite evaluate_eqn in Ext;cbn[YzQ evaluate_body eval lookup_kvar]in Ext;rewrite K in Ext;change(evaluate(YPk,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yjt 48)=eval s(Yjt 48))by(apply(YRB s entry node 48 Node Ne);reflexivity).
destruct(YbJy entry mid(Yn7 clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y4e entry child=Y14 child tag len)by(unfold Y4e,YbJ7,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YPk=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybf key YPk Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
pose proof(YI _ _ _ _ Ext M)as Mm.
refine(Qdc2.work_most _ _ _ _(QQz.flat_seq _ _ _(Ylnt+10) (Ylnx+Ylhb)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros after Skip.
rewrite evaluate_eqn in Skip;cbn[YzQ evaluate_body eval lookup_kvar]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
refine(Ylnq mid hp fp sp(n2w count)Ylnx Mm _ Ord Measured _ _);[unfold YaH;rewrite G;exact P|rewrite C;exact Small|].
intros e(Mc&Ar&Be&Keep' &Bf&Of&Un&_)Room;rewrite C in Room.
set(hw:=Ykz(n2w count))in*.
assert(Stay:forall x w,x<>strlit "hl" ->x<>strlit "buf" ->x<>strlit "off" ->Ya entry x w ->framed x YPk=true ->Ya e x w).
{ intros x w N1 N2 N3 H Q;apply Keep';[exact N1|exact N2|exact N3|exact(Keep x w H Q)]. }
assert(Cp:Ya e(strlit "cbuf")compact)by(apply Stay;[discriminate|discriminate|discriminate|exact Co|reflexivity]).
assert(Lp:Ya e(strlit "clen")clen)by(apply Stay;[discriminate|discriminate|discriminate|exact Cl|reflexivity]).
assert(Np:Ya e(strlit "node")node)by(apply Stay;[discriminate|discriminate|discriminate|exact Ne|reflexivity]).
assert(Kp:Ya e(strlit "k")(n2w 2))by(apply Stay;[discriminate|discriminate|discriminate|exact K|reflexivity]).
assert(Owned:holds frame(memory e)).
{ apply(holds_local frame(memory mid)(memory e));[intros a Live;apply Un;specialize(Out a Live);lia|rewrite Mem;exact Own]. }
assert(De:memaddrs e=memaddrs s)by(rewrite(proj2 Mc),(proj2 M);reflexivity).
assert(Fir:Ype e compact clen cf).
{ destruct((n2w 0<+clen)%w)eqn:Pos;[|unfold Ype in*;rewrite Pos in*;exact First].
apply(Y3g s e _ _ _ De(eq_trans Be BE));[rewrite Un by(left;apply Low;reflexivity);rewrite Mem;reflexivity|exact First]. }
assert(Cur:eval e YbHL=Some(ValWord(hp+n2w hw)%w))by exact(YbHO e hp hw Bf Of).
assert(Lim:w2n hp+hw+128<dimword 64).
{ assert(Hb:hw<=9)by(unfold hw;pose proof(YbH5(n2w count));lia).
assert(w2n hp<=w2n Yy)by lia;change(w2n Yy)with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia. }
assert(KAt:w2n(hp+n2w hw)%w=w2n hp+hw)by(apply Yo;lia).
apply(Ylo2 e 2);[discriminate|reflexivity|exact Mc|exact Kp|right].
intros u Mu Du Lu b l r v z En Run Mz.
pose proof(encoded e YbHL(Var Local(strlit "cbuf")) (Var Local(strlit "clen")) (hp+n2w hw)%w compact clen cf b l r v z Mc Cur Cp Lp Fir ltac:(rewrite KAt;lia)CS En Run)as Un2;rewrite KAt in Un2.
assert(Kept:holds frame(memory u)).
{ apply(holds_local frame(memory e)(memory u));[intros a Live;rewrite Mz;apply Un2;specialize(Out a Live);unfold count in*;lia|exact Owned]. }
destruct(Sources _ Kept)as(ChildEq&Tg2&Ln2).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu by discriminate;exact Np).
apply(Ylo3 u child tag len Mu);[|intros _;exact Tg2|intros _ _;exact Ln2|exact Short].
rewrite(YRB s u node 48 Node Nu ltac:(rewrite Du;exact De)ChildEq);exact Ptr.
Qed.
Theorem Ylo5(s:state 64 F)fr node hp payload compact clen cf value vlen vf:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ype s compact clen cf ->Ype s value vlen vf ->eval s(Yjt 48)=Some(ValWord value) ->eval s(Yjt 56)=Some(ValWord vlen) -> (forall a,YbHY node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=Yn7 clen cf+Yn7 vlen vf ->Y7 s ->work s finish_code Ylnz.
Proof.
intros M Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Ar.
rewrite Ylns.
refine(Qdc2.work_most _ _(Ylny+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 1))by(apply(YyF s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vpay:pay=ValWord payload).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
assert(Vcbuf:cbuf=ValWord compact).
{ lazymatch type of Ecbuf with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 24 compact cbuf);[|exact Compact|exact Ecbuf]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst cbuf.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(Ylny+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clv Eclv.
assert(Vclv:clv=ValWord clen).
{ lazymatch type of Eclv with eval ?st _=_=>eapply(YyF st(strlit "fr")fr 32 clen clv);[|exact Length|exact Eclv]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clv.
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
unfold finish_rest.
refine(Qdc2.work_most _ _ _ _(QQz.flat_seq _ _ _(Ylnt+10) (Ylnx+Ylhb+Ylnt+1100)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Ext.
pose proof(YbHu _ _ _ _(or_introl eq_refl)K Ext)as ->.
refine(Qdc2.work_most _ _ _ _(QQz.flat_seq _ _ _(Ylnt+10) (Ylnx+Ylhb)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Branch.
pose proof(YbHu _ _ _ _(or_intror eq_refl)K Branch)as ->.
destruct Ar as(h0&fp&sp&P&Ord).
refine(Ylnq entry h0 fp sp payload Ylnx Me P Ord Pa PS _).
intros e(Mc&_&_&Keep&_)_;apply(Ylo2 e 1);[discriminate|reflexivity|exact Mc|apply Keep;[discriminate|discriminate|discriminate|exact K]|left;reflexivity].
Qed.
End Edge.
End QdxJ.
Module QdxK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT Qlx QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qlx Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qaf1.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QqX QQ QaSV Qas QG QaSm QaT4 QyZ Qan.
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
Import QN QT QU QQ Qbb QaIo QaSn Qcm Qas QJ QaSm Qan.
Import Parameters.
Import QaT5 QyZ QcB QaV QqX QaT4 Qlh QJ QG QeN QaTa QdxE Qaep Qaez Qaf0 QdxD.
Local Example first_checks:Ywe gLT gTop/\Ywe gTop gR3/\Ywe gR3 gR2/\Ywe gR2 gR1/\Ywe gR1 gR0/\ Ywe gR0 gFr/\Ywe gFr gMk/\forallb(Yrh mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeI gLT QG.entry_call=[YDL] /\YeI gTop QG.entry_call=[YdJf] /\ YeI gR3 QG.entry_call=[rb3] /\YeI gR2 QG.entry_call=[rb2] /\YeI gR1 QG.entry_call=[rb1] /\ YeI gR0 QG.entry_call=[YbGo] /\YeI gFr QG.entry_call=[fr_dec] /\YeI gMk QG.entry_call=[FB] /\ YeI sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Ywe mW mS/\Ywe mS mF/\Ywe mF mCh/\Ywe mCh mK/\Ywe mK mR/\Ywe mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeI mS QG.entry_call=[YdNm] /\YeI mF QG.entry_call=[YdNl] /\ YeI mCh QG.entry_call=[YdNk] /\YeI mK QG.entry_call=[k_dec] /\ YeI mR QG.entry_call=[Yiw] /\YeI mL QG.entry_call=[YQ0].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition typed_fill_entry {F}(e:state 64 F):=exists h node,mapped e/\Y7 e/\Ya e(strlit "node")node/\ typed_encoding_root e h node/\Yb5 e Yc2 Yc1 YG.
    Definition typed_root_entry {F}(e:state 64 F):=exists h node,Ya e(strlit "node")node/\typed_encoding_root e h node.
End QdxK.
Module QdxL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import Qbq QQ QT Qlx QoH QJ Qmu.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import Qgn.
Import asm.
Import Qaf QaN.
Import Parameters.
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
Import QN QT QU Qbb QaIo Qa8O.
Import QaT0 QaTV QaTQ QaTF QPO QaSr Qa7s Qrm QnC Qas Qgn QfY Qa8K QyZ QcT QQ Qdx1 QdxA Qdx9 Qdx0.
Import ProtectedGlobal Qoz.
Import Qa8L Qlx QJ Qaez.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import Qbq QQ QT Qlx QoH QJ Qmu.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
Import Qa8g QnC QfY.
Import Qa8K Qa8M Qa8x Qa90 Qa8L QdqR.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
Import Qa8K.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import Qa82.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz QQ Qdc2 Qdc3 Qau Qdc4 QbJ.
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
Import QN QT QU QQ Qb5 QaA.
Import List Lia Bool.
Import Qa82 Q0y Qdc6 Qdc5 QQz Qdc2 QdqV Qdwy.
Import QdxF QdxG.
Import QdxF QdxG QdxH.
Import Qa8K Qa82 QdxF QdxG QdxH QdxI.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
Import Qa8g Qa8M Qa8L QnC QfY.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import QaP QnV Q0y Qoz Qas Qa82 QU.
Import SourceSemantics.
Import Qa8g Qa8M Qa8L QnC QfY.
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
Import QN QT QU QaN QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QbX Qbb QqB.
Import alignment.
Import Qa82 Qa8K Qa8L QnC QfY QyZ QPO Qqd Qoz Qa90 Qa8x Qa8M Qrm QoH Qlx Qa7s Qdwy Qdx0 Qdx9 QdxD QdxF QdxG QdxH QdxI QdxJ.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Ylo6(m:Yxe) (node:word 64):Prop:= (m node=panSem.Word(n2w 2) ->theWord(m(node+n2w 48)%w)<>n2w 0 ->w2n(theWord(m(theWord(m(node+n2w 48)%w)+n2w 16)%w))<=Qdwy.YlnX) /\ (m node=panSem.Word(n2w 3) ->forall i,i<16 ->YkV m node i<>n2w 0 ->w2n(theWord(m(YkV m node i+n2w 16)%w))<=Qdwy.YlnX).
Lemma Ylo7 {F}(s:state 64 F)h hp live kinds node:Ydo s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Ylo6(memory s)node.
Proof.
intros(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_)(_&Cache&_)In.
destruct(Graph node In)as(Tag&Edges).
split.
- intros Two Nz;rewrite Two in Tag;destruct(kinds node);try(apply(f_equal w2n)in Tag;vm_compute in Tag;discriminate Tag).
cbn[YDD]in Edges;destruct Edges as[Zero|Live];[contradiction|exact(proj2(proj2(Cache _ Live)))].
- intros Three i Lt Nz;rewrite Three in Tag;destruct(kinds node);try(apply(f_equal w2n)in Tag;vm_compute in Tag;discriminate Tag).
cbn[YDD]in Edges;destruct(Edges i Lt)as[Zero|Live];[contradiction|exact(proj2(proj2(Cache _ Live)))].
Qed.
Theorem Ylo8 {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdOO=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YsT,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Yk4 u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YJI u fr node/\Ylo6(memory u)node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YzJ]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YzJ]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)Ybv=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))Ybv)by exact(YeJ Ybv(YsT,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,Ybv in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[YzJ]in Top.
assert(Top0:Ya(dec_clock w)Ybv fr0)by exact Top.
pose proof(YyF _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YmH(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YmH(kinds n)))by(apply(YyF _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YmH(kinds n))))in Scan.
assert(K:Ya en Ybv fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YmH(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,Ybv,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Yk4 en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(Yceu en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YzJ]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeJ(strlit "nd")(YsT,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- split;[exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du)|exact(Ylo7 u h hp live kinds n Pu' Tu Inn)].
Qed.
Definition call_fee:N:=Eval vm_compute in Ylnz+100.
Lemma finish_known:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(finish_code,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylo9:YzY=panLang.Call(Some(None,None))(strlit "_node_rlp_finish")[Var Local(strlit "top");Var Local(strlit "nd")].
Proof. vm_compute;reflexivity. Qed.
Section Row.
Context {F:Type}.
Local Abbreviation work:=(@Qb5.Ybr F).
Lemma YloA(s:state 64 F)fr node:mapped s ->Ya s Ybv fr ->Ya s(strlit "nd")node ->YbK9 s fr node ->Ylo6(memory s)node ->work s YzY call_fee.
Proof.
intros Map Top Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash) (_&Short).
rewrite Ylo9;refine(Qdc2.work_most s _ _ _(QQz.flat_call s _ _ _ Ylnz(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,Ybv in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbJb(memory s)node child tag value vlen).
refine(Qdc2.work_most entry _ _ _(Ylnw entry frame fr node hp fp scratch st pad child tag len value vlen vf Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbJd _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbJc _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash _)_);[|vm_compute;discriminate].
intros i Lt Nz Tz;destruct(Reads i Lt)as(Slot&Sub);destruct(Sub Nz)as(_&Sub2);pose proof(Short Tag i Lt)as X;unfold YkV in X;rewrite Slot in X;cbn[theWord]in X;specialize(X Nz);rewrite(Sub2 Tz)in X;exact X.
Qed.
Lemma YloB(s:state 64 F)fr node:mapped s ->Ya s Ybv fr ->Ya s(strlit "nd")node ->YbK2 s fr node ->Ylo6(memory s)node ->work s YzY call_fee.
Proof.
intros Map Top Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16) (Short&_).
rewrite Ylo9;refine(Qdc2.work_most s _ _ _(QQz.flat_call s _ _ _ Ylnz(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,Ybv in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbK1(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbK0;cbn;auto. }
apply(Ylo4 entry frame fr node hp fp scratch st pad compact clen cf child tag len Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16).
intros Nz _;pose proof(Short Kind)as X;rewrite Ptr in X;cbn[theWord]in X;specialize(X Nz);rewrite Length in X;exact X.
Qed.
Lemma YloC(s:state 64 F)fr node:mapped s ->Ya s Ybv fr ->Ya s(strlit "nd")node ->YbHz s fr node ->Y7 s ->work s YzY call_fee.
Proof.
intros Map Top Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Ar.
rewrite Ylo9;refine(Qdc2.work_most s _ _ _(QQz.flat_call s _ _ _ Ylnz(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,Ybv in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-Qb5.Ybr ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yjt i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yjt;cbn[eval];rewrite(Ybh entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
exact(Ylo5 entry fr node hp payload compact clen cf value vlen vf Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Ar).
Qed.
Definition scan_price:N:=Eval vm_compute in match QdKD.cell_body QdqQ.YNf YsT with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match QdKD.cell_body QdqQ.YNf YNo with Some n=>n|None=>0 end.
Print scan_price.
Print push_price.
Definition arm_fee:N:=Eval vm_compute in N.max push_price(call_fee+300).
Definition short_row:N:=Eval vm_compute in scan_price+arm_fee+2000.
Print short_row.
Lemma row_shape:Yiw=Dec(strlit "nd")One YdOO(Dec(strlit "k")One k_read(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0)) (Seq YsT(If Yb6X YNo YU8))))).
Proof. vm_compute;reflexivity. Qed.
Definition YloD:=match YU8 with Seq _ p=>p|_=>panLang.Skip end.
Lemma YloE:YU8=Seq YzY YloD.
Proof. vm_compute;reflexivity. Qed.
Theorem row_work(w:state 64 F)h live kinds sp fr rest:loop_inv w h live kinds ->Yk4 w sp(fr::rest) ->work(dec_clock w)Yiw short_row.
Proof.
intros I Pk;pose proof I as(M&Ar&_).
assert(M0:mapped(dec_clock w))by exact M.
assert(A0:Y7(dec_clock w))by exact Ar.
rewrite row_shape.
refine(Qdc2.work_most _ _(scan_price+arm_fee+2000)_ _ _);[|vm_compute;discriminate].
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(scan_price+arm_fee+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vnd En.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(scan_price+arm_fee+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vk Ek.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(scan_price+arm_fee+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vc Ec.
refine(Qdc2.work_most _ _ _ _(Qdc6.YNp _ _ _ _ _(scan_price+arm_fee+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vf Ef.
cbn[eval]in Ec,Ef;injection Ec as<-;injection Ef as<-.
match goal with|-Qb5.Ybr ?st _ _=>change st with(pre_scan(dec_clock w)vnd vk)end.
assert(Mp:mapped(pre_scan(dec_clock w)vnd vk))by exact M.
refine(Qdc2.work_most _ _ _ _(QQz.flat_seq _ _ _(scan_price+10) (arm_fee+1000)_ _)_);[apply piece;[exact Mp|vm_compute;reflexivity]| |lia].
intros u Scan;pose proof(YI _ _ _ _ Scan Mp)as Mu.
refine(Qdc2.work_most u _ _ _(Qdc5.flat_if u _ _ _ arm_fee _ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros _ _ _;apply piece;[exact Mu|vm_compute;reflexivity]. }
intros _ _ _.
rewrite YloE.
refine(Qdc2.work_most u _ _ _(QQz.flat_seq u _ _ call_fee 200 _ _)_);[| |vm_compute;discriminate].
2:{ intros y Y;apply piece;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity]. }
assert(Pp:Yk4(pre_scan(dec_clock w)vnd vk)sp(fr::rest)).
{ destruct Pk as(G&Low&Top&Links);split;[exact G|split;[exact Low|split;[|exact Links]]].
cbn[YzJ]in*;unfold pre_scan,Ybv,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
pose proof(YbI3 _ u sp fr rest(proj1 Mp)Pp Scan)as Pu.
destruct(Ylo8 w u h live kinds vnd vk I En Ek Scan sp fr rest Pu)as(node&Nd&D&Links).
pose proof Pu as(_&_&Top&_);cbn[YzJ]in Top.
destruct D as[D|[D|D]].
- apply(YloC u fr node Mu Top Nd D).
assert(Q:arena_check walk_helpers YsT=true)by(vm_compute;reflexivity).
exact(YvQ _ YbGj _ Q(pre_scan(dec_clock w)vnd vk)u None Mp A0 Scan Logic.I).
- exact(YloB u fr node Mu Top Nd D Links).
- exact(YloA u fr node Mu Top Nd D Links).
Qed.
End Row.
End QdxL.
Module QdxM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qp9.
Import Parameters.
Import Qp9 QmQ Qf1.
Import QaX QAd QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QPO.
Import QaSr Qp9 Qdx0 QaTc.
Definition typed_root_handle {F}(s:state 64 F)h:=exists hp root live kinds,Ydo s h hp live kinds/\indexed_node_data s h live kinds/\memory s h=Word root/\YfG live root.
End QdxM.
Module QdxN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf2 QJ QcB Qav QG QT QN SiteTracker QU QeN QiQ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaf5.
Local Definition fill_marker(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _) =>bool_decide(f=strlit "scratch_mark") &&bool_decide(g=strlit "scratch_alloc") |_=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:forallb(Yrh fill_marker fill_name)(functions guestAst)=true/\ forallb(YaG(Yij fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij fill_marker(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma node_entry {F}(s:state 64 F)f body ls sh key node:code s=Yi ->FLOOKUP Yi f=Some([(strlit "node",One)],(body,sh)) ->QJ.entry_call s f[Var Local key]body ls sh ->Ya s key node ->Ya(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(Yor _ _ _ _ _ _ _ _ _[ValWord node]C Decl En ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_& ->);reflexivity.
Qed.
Import QaTc QaTa QdxM QdxE.
Corollary fill_origin_layout {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\node<>n2w 0/\ Ya en(strlit "node")node/\Yl en=Yl root/\ (typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(YdOs start en C At)as(root&h&node&Visit&Handle&Domain&Cell&Live&Local&Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp&rootnode&nodes&kinds&Pool&Data&Read&Child).
rewrite Cell in Read;injection Read as<-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root(Yl en)h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.
End QdxN.
Module QdxO.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QUa QyZ QaSr Qp9 QaP QdxM Qdx0 QaTd.
Definition indexed_root_fields {F}(s:state 64 F)h:=exists root live kinds,memory s h=Word root/\YfG live root/\holds(Yk8 kinds live)(memory s) /\ indexed_node_data s h live kinds.
Theorem join_indexed_root_fields {F}(s:state 64 F)h:Y7E s h ->indexed_root_fields s h ->typed_root_handle s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High& (Root&Sec) &Blocks&Graph&Valid&Paths&Height) (r&nodes&tags&R&Vr&TypedGraph& (Value&Cache&Edges)).
rewrite Root in R;injection R as<-.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yk8 kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDD in*;destruct(kinds n);try exact Logic.I.
- apply YcfO;assumption.
- intros i LT;apply YcfO;auto. }
exists hp,root,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(conj Root(YcfO live nodes root Valid Vr))].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QdxO.
Module QdxP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QaKs QaKv QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y QaKv QaOt Qae.
Import QaTd Qgq QdxO QaTe.
Definition matched_builder_result {F}(s:state 64 F)hdr lower:=forall h head post,Yn s h ->w2n hdr<=w2n h ->YcHc head h ->YcWC head hdr h ->reached(Yh guestFn_build_mpt_indexed)s Ytb head ->Ya head(strlit "i")(n2w 0) -> (forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) -> (forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->evaluate(Ytb,head)=(None,post) ->lower<=clock post ->indexed_root_fields post h.
End QdxP.
Module QdxQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QyZ QnV Q0y Qgq QhG QaTe QhJ QdxP QaTl.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y5n entry mark arr n ->(0<n ->YxY start hdr arr) ->matched_builder_result entry hdr lower.
End QdxQ.
Module QdxR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QQ.
Import lemmas.
Import QdM QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ QaO Qf1.
Import QaX QAd QbJ QY QaKs Qw2 QaKv.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QdM QaOt QaPK Qai.
Import QhG Qaw Qah Qae QaN QaTd QhJ QaTl Qfh QaS0 QaKs QyZ QcZ QdxO QdxQ QaTn.
Definition descriptor_row_results {F}(start:state 64 F)hdr lower:=forall row t h arr n i,reached QG.entry_call start Yhf row ->YcWC row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yod row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhf,row)=(None,t) ->lower<=clock t ->indexed_root_fields t h/\Yod t arr h n.
Lemma empty_index_root_fields {F}(s:state 64 F)h:YcHc s h ->indexed_root_fields s h.
Proof.
intros(_&_&_&_&_&_&_&_&_&Root&_);exists(n2w 0),(fun _:word64=>False),(fun _:word64=>leaf_block).
split;[exact Root|split;[left;reflexivity|split;[intros n[]|split;[intros n off[]|split;intros n[]]]]].
Qed.
Theorem descriptor_rows_build input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_row_results start hdr lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved RowResult entry mark arr n Enter Call Order h head t Hp Low Owned Inv Loc I0 Keys Old Loop End.
pose proof Call as(H&_&_&Bound&Room&_);unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
destruct(Ycfg entry head mark arr n Call Keys Old)as(Arr&Count&V).
pose proof(reached_trans _ _ _ _ _ _ Enter Loc)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YccA start mark hdr lower M(Yab _ _ _ D)Low Prior Saved)as Writes.
assert(All:forall fuel s,clock s=fuel ->reached Ytb head Ytb s ->YcWC s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->evaluate(Ytb,s)=(None,t) ->indexed_root_fields t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yhf,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yhf,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ Yhf eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YceL input ctxt s0 k(dec_clock s)hdr arr D M(Yab _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct Tree as(Graph&Tab&Hm);pose proof(YcWs input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybf(strlit "slice_arr")Yhf eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybf(strlit "n")Yhf eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv(empty_index_root_fields head mark Owned)Arr Count V Loop).
Qed.
End QdxR.
Module QdxS.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QaTd QaSo Qf8 QaSs QyZ QaL1 QaP Qqd QdxM QdxO Qdwy QaTq.
Theorem frame_high_root_fields {F}(s t:state 64 F)h:typed_root_handle s h ->(forall a,w2n h<=w2n a ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&_&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)W.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Yk8 kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YceP _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkH(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdxS.
Module QdxT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP Qaa.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qw2 QD8 QaKv QbJ QfB QaT.
Import SourceSemantics.
Import QaTr.
Local Opaque guestAst Yi evaluate.
Import QaTq QaTd Qfh QaTc Qf8 QgJ QdxS QdxO QdxM.
Theorem indexed_row_descriptor_frame {F}(row st:state 64 F)h arr dst i n:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord dst) ->w2n dst+16<=w2n arr ->w2n arr+16*n<=w2n h ->Yod row arr h n ->typed_root_handle row h ->follows_route[binding_tail;seq_first]Yhf row indexed_set_call st ->indexed_root_fields st h/\Yod st arr h n/\globals st=globals row.
Proof.
intros C Ix Key Low Room V Graph(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z dst i val C D0 W ltac:(pose proof(w2n_lt arr);lia)Run)as(width&Limit&_&G&Mem).
assert(Older:forall a,w2n arr<=w2n a ->memory z a=memory row a)by(intros;apply Mem;right;lia).
split;[apply(frame_high_root_fields row _ h Graph);intros;apply Older;lia|].
split;[|exact G].
intros j J;destruct(V j J)as(ptr&len&P&L&R);exists ptr,len.
change(memory z(arr+n2w(16*j))%w=Word ptr/\memory z(Ypl arr j)=Word len/\(YmE h ptr len/\len<>n2w 0)).
unfold Ypl in*;rewrite !Older by(rewrite Yo;pose proof(w2n_lt h);lia);auto.
Qed.
End QdxT.
Module QdxU.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu Qw2 QaKv QaOf QaOe QcG Qah QG Qaw QaKm.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdk Qaz Qa6Q Qak QaOp QaOd QaKx QaZ QbB.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaTn QaTp QaTr QaTd Qf8 QaTc QaOo QaOe QdxR QdxT QdxO QdxM QaTs.
Definition tracked_descriptor_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:=forall s t h hdr arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YmE h ptr len/\len<>n2w 0) ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->YcW9 s ->Ycz s hdr ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->indexed_root_fields t h/\Yg5 t arr h n.
Definition descriptor_setter_effect {F} := @tracked_descriptor_setter_effect Ycfm F.
Theorem descriptor_rows_via_setter input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in descriptor_setter_effect start lower ->descriptor_row_results start hdr lower.
Proof.
intros D start Effect row t h arr n i Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values(key&Key&Safe)Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YcHp _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya1 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhf row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHN _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcVs input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcWA input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcVr start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb1a Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHj setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(join_indexed_root_fields row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcW8 start row Yhf M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycfp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVt st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcZ _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h hdr arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Low Ord Order T Call Time).
Qed.
End QdxU.
Module QdxV.
Import QaTo.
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
Import QN QT QU Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTd QaSr QaSo Qf8 QaSs QyZ QaL1 QaP Qqd QPO QdxO Qdx0 Qdwy Qp9 QWU QgJ QaTt.
Definition typed_returned_node {F}(s:state 64 F)h r:=exists hp live kinds,Ydo s h hp live kinds/\indexed_node_data s h live kinds/\YfG live r.
Theorem tracked_publish_typed_indexed_root `{pair_check:DescriptorPairCheck} {F}(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->typed_returned_node s h root ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcHw,s)=(Some(panSem.Return ret),t) ->indexed_root_fields t h/\Yg5 t arr h n.
Proof.
intros Hm Root(hp&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &In)Desc Size Run.
destruct(YcHx s t h root ret Hm Root Run)as(_&_&Mem).
assert(New:memory t h=Word root)by(rewrite Mem;destruct(decide _);congruence).
assert(Other:forall a,a<>h ->memory t a=memory s a)by(intros;rewrite Mem;destruct(decide _);congruence).
split.
2:{ intros j J;destruct(Desc j J)as(ptr&len&P&L&Range);exists ptr,len;unfold Ypl in*.
rewrite !Other;try assumption;try tauto;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(W:forall a,w2n h+16<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Other;intro Eq;subst;lia).
clear Desc Size n.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[exact New|split;[exact In|split;[exact(holds_local(Yk8 kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YceP _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkH(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdxV.
Module QdxW.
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
Import QN QT Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QaTc QaTd QaSo Qf8 QaSs QyZ QaL1 QaP Qqd Qae QdxM QdxO Qdwy QaTu.
Theorem frame_window_root_fields {F}(s t:state 64 F)h base:typed_root_handle s h ->Yn s base ->(forall a,w2n h<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&Room0&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)Hb W;unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yo by lia;lia. }
assert(G:forall a,Y2A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcI3(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Yk8 kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YR2 h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YceP _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkH(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold YkV;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdxW.
Module QdxX.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP Qaa QHd.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ Qtu QD9 QyZ.
Import alignment.
Local Opaque guestAst.
Import QaTu QaTc QaTd QgJ QdxW QdxM QdxO QaTv.
Theorem tracked_setter_binding_fields `{pair_check:DescriptorPairCheck} {F}(start st before:state 64 F)h arr n out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")h ->typed_root_handle st h ->Yg5 st arr h n ->FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgG out<=w2n arr ->w2n arr+16*n<=w2n h ->child_run setter_body st YPN before ->indexed_root_fields before h/\Yg5 before arr h n.
Proof.
intros M Base At H Typed V Out Low Size Edge.
destruct Typed as(hp&root&live&kinds&Pool&Data&R&I).
pose proof Pool as(_&_&_&Hp&_&_&Room&_).
pose proof(Ycfq start st before h hp out M Base At H Hp Out Edge)as W.
split.
- apply(frame_window_root_fields st before h hp);[exists hp,root,live,kinds;auto|exact Hp|intros;apply W;lia].
- intros j J;destruct(V j J)as(ptr&len&P&L&Range);exists ptr,len;unfold Ypl in*.
rewrite !W by(rewrite Yo;pose proof(w2n_lt hp);lia);auto.
Qed.
End QdxX.
Module QdxY.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIo.
Import QyZ QaSr Qp9 QaP Qdx0 QaTd QaTt Q6A QdxV QaTx.
Definition returned_node_fields {F}(s:state 64 F)h root:=exists nodes tags,YfG nodes root/\holds(Yk8 tags nodes)(memory s) /\indexed_node_data s h nodes tags.
Lemma null_returned_node_fields {F}(s:state 64 F)h:returned_node_fields s h(n2w 0).
Proof.
exists(fun _:word64=>False),(fun _:word64=>leaf_block);split;[left;reflexivity|].
split;[intros n[]|split;[intros n off[]|split;intros n[]]].
Qed.
Theorem join_returned_node_fields {F}(s:state 64 F)h root:path_returned_root s h root ->returned_node_fields s h root ->typed_returned_node s h root.
Proof.
intros(hp&out&dst&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High&Sec&Blocks&Graph&Valid&Paths&Height) (nodes&tags&Vr&TypedGraph& (Value&Cache&Edges)).
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Yk8 kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YDD in*;destruct(kinds n);try exact Logic.I.
- apply YcfO;assumption.
- intros i LT;apply YcfO;auto. }
exists hp,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(YcfO live nodes root Valid Vr)].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QdxY.
Module QdxZ.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIo.
Import QaSr QaSo Qf8 QyZ QaP QwY Qqd Qae Qdx0 Qdwy QdA QaTz QaKR.
Import Parameters SourceSemantics.
Import alignment.
Import QaU0.
Theorem fresh_indexed_node_data {F}(s t:state 64 F)h hp live kinds k:Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->holds(YR2 h(Yf4 kinds hp k)(fun x=>live x \/x=hp))(memory t) ->aligned 3 hp ->ordinaryDomain(hp+n2w 16)%w ->w2n(theWord(memory t(hp+n2w 16)%w))<=YlnX -> (match k with hashed_block=>False|leaf_block=>True|extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->YkV(memory t)hp i<>hp end) ->indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp k).
Proof.
intros Blocks(_&Cache&Edges)W V Al D Len Fresh;split;[exact V|].
assert(Old:forall n,live n ->Yf4 kinds hp k n=kinds n).
{ intros n I;unfold Yf4;destruct(decide _)as[->|];[pose proof(proj1 Blocks hp I);pose proof(YkH(kinds hp));lia|reflexivity]. }
assert(Fit:forall n off,live n ->off+8<=YcX(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);apply W;rewrite Yo;pose proof(w2n_lt hp);lia. }
split.
- intros n[I| ->];[|auto]. destruct(Cache n I)as(A&Dom&Bound).
rewrite Fit;[auto|exact I|pose proof(YkH(kinds n));lia].
- intros n[I| ->];[|unfold Yf4;destruct(decide _);congruence].
rewrite Old by exact I;specialize(Edges n I);destruct(kinds n)eqn:K;try exact Edges.
+rewrite Fit;[exact Edges|exact I|rewrite K;cbn;lia].
+intros i B;unfold YkV,QwY.slot_address;rewrite Fit;[exact(Edges i B)|exact I|rewrite K;change(32+i*8+8<=176);lia].
Qed.
Theorem fresh_indexed_branch_data {F}(s t:state 64 F)h hp live kinds ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp branch_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Run.
destruct(Ycfw s t h hp live kinds ret M H(conj Lo Cap)Al Blocks(proj1 Data)Run)as(R&V).
destruct(YaGo s t hp ret(proj1 M)H Cap Al Run)as(_&Room&Fit&_&Keep).
destruct(YcDb s t hp ret(proj1 M)H Cap Al Run)as(_&Zero).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds branch_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- change 16 with(8*2);rewrite(Zero 2 ltac:(lia));vm_compute;discriminate.
- intros i B;unfold YkV,QwY.slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite(Zero(4+i)ltac:(lia)).
change(n2w 0<>hp);intro Eq;subst hp;change(w2n(n2w 0:word64))with 0 in Lo;change sourceBase with 2701131776 in Lo;lia.
Qed.
End QdxZ.
Module Qdxa.
Import QaTo.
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
Import QN QT QU QQ Qbb Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIo.
Import QaSr Qf8 QyZ QaP Qae Qdx0 QaTz.
Import Parameters SourceSemantics.
Import alignment.
Import QaU0 QaU1 QaU2 Qf8 QdxZ QaU3.
Theorem fresh_indexed_leaf_data {F}(s t:state 64 F)h hp live kinds nib nlen ptr len ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->w2n h<=w2n hp ->Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds ->YmE h ptr len ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp leaf_block).
Proof.
intros M H(Lo&Cap)Al Low Blocks Data Range Ni Nl P L Run.
destruct(Ycfz s t h hp live kinds nib nlen ptr len ret M H Cap Low Blocks(proj1 Data)Range Ni Nl P L Run)as(R&V).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(Y3C s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
pose proof(Ycg0 s t hp nib nlen ptr len ret(proj1 M)H Ni Nl P L Run)as Z.
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds leaf_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- exact Logic.I.
Qed.
Theorem fresh_indexed_extension_data {F}(s t:state 64 F)h hp live kinds nib nlen child ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->aligned 3 hp ->Yjl(w2n hp)live kinds ->indexed_node_data s h live kinds ->child<>hp ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\indexed_node_data t h(fun x=>live x \/x=hp)(Yf4 kinds hp extension_block).
Proof.
intros M H(Lo&Cap)Al Blocks Data Old Ni Nl Ch Run.
destruct(Ycfx s t h hp live kinds nib nlen child ret M H Cap Blocks(proj1 Data)Ni Nl Ch Run)as(R&V).
assert(Sc:Yzs(List.map strlit["nib";"nlen";"child"])s)by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(YaAR s t hp ret(proj1 M)H Cap Sc Run)as(_&Room&Fit&_&Keep).
destruct(Ycg2 s t hp nib nlen child ret(proj1 M)H Ni Nl Ch Run)as(Z&Edge).
split;[exact R|apply(fresh_indexed_node_data s t h hp live kinds extension_block Blocks Data);try assumption].
- intros;apply Keep;left;lia.
- apply fresh_cache_domain;[exact Lo|lia|exact Al].
- rewrite Z;vm_compute;discriminate.
- rewrite Edge;exact Old.
Qed.
End Qdxa.
Module Qdxb.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QXt Qax QyZ QaLx QaLz QaTx QaU3 Qf8 QaSr QaTt Q2z Qac QdxY Qdxa Qdx0 QdxV.
Local Opaque guestAst evaluate Yi.
Import QaU4.
Theorem tracked_typed_path_leaf_result `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h nib nlen ptr len ret arr count:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_node_new_leaf)s ->YcK0 s h nib nlen ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YmE h ptr len ->Yg5 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r/\typed_returned_node t h r/\Yg5 t arr h count.
Proof.
intros M B At Buf Ni Nl Ptr Len Range Descs Room Run.
destruct(YcK6 start s t h nib nlen ptr len ret M B At Buf Ni Nl Ptr Len Run)as(r&R&Struct).
destruct(YMy start s(Yh guestFn_node_new_leaf)M B eq_refl At)as(hp&H&Low&Cap&Al).
destruct Buf as(hp0&out&dst&old&sec&live&kinds& (P&_&_&Head&_) &_);rewrite H in P;injection P as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(empty:=fun _:word64=>False);set(tags:=fun _:word64=>leaf_block).
assert(Blocks:Yjl(w2n hp)empty tags)by(split;[intros n[]|intros a b[]]).
assert(Data:indexed_node_data s h empty tags)by(split;[intros n off[]|split;intros n[]]).
destruct(fresh_indexed_leaf_data s t h hp empty tags nib nlen ptr len ret Ms H(conj Low Cap)Al ltac:(lia)Blocks Data Range Ni Nl Ptr Len Run)as(R' &More).
rewrite R in R';injection R' as<-.
assert(Sc:Yzs(List.map strlit["nib";"nlen";"vptr";"vlen"])s)by(intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(Y3C s t r ret(proj1 Ms)H Cap Sc Run)as Fresh.
exists r;split;[exact R|split;[apply(join_returned_node_fields t h r Struct)|exact(Ycg3 s t h r arr count 64 ret Fresh Descs Room ltac:(lia))]].
exists(fun x=>empty x \/x=r),(Yf4 tags r leaf_block);split;[right;right;reflexivity|split;[|exact More]].
intros x[[]| ->];unfold Yf4;destruct(decide(r=r))as[_|No];[|congruence].
split;[|exact Logic.I].
rewrite(YcHy s t r nib nlen ptr len ret(proj1 Ms)H Ni Nl Ptr Len Run);reflexivity.
Qed.
End Qdxb.
Module Qdxc.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd QbJ QRu Qf1 QaLx.
Import asm.
Import QaU4 QaM0 QaTt Qf8 Qdxb QdxV QaU5.
Theorem tracked_assigning_typed_path_leaf `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h dst vp vl arr n:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8)s ->YcK7 s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YmE h vp vl ->Yg5 s arr h n ->w2n arr+16*n<=w2n h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcK8,s)=(None,t) ->exists r,Ya t dst r/\typed_returned_node t h r/\Yg5 t arr h n.
Proof.
intros M B Site(key&len&level&K&L&Lv&Bound&Buffer)P0 L0 Range V Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YAW;exact E]]]. }
unfold YcK8 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
rewrite P0,L0 in Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord vp;ValWord vl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Pt:Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vl)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
pose proof(YcK2 s h key len(w2n level)Buffer Bound)as Suffix;rewrite n2w_w2n in Suffix.
rewrite<-(word_sub_w2n len level)in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(tracked_typed_path_leaf_result start entry z h(key+level)%w(len-level)%w vp vl v arr n M B At Suffix(proj1 Ni) (proj2 Ni) (proj1 Pt) (proj2 Pt)Range V Room Leaf)as(r& -> &Ready).
exists r;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End Qdxc.
