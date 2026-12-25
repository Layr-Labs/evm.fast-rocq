From Candidate Require Import ProofBatch0017 ProofBatch0000 ProofBatch0001.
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
From Galette.cakeml.compiler.backend Require backend_common labLang stack_to_lab stackLang wordLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_word lab_to_target word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_stack.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps wordSem targetSem backendProps stackSem stackProps targetProps wordConvs.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof backendProof word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof.
From InitE.Compilation Require StackNames Sections CompilerConfig Frontend WordPipeline Stack RawCalls StackAllocation StackRemoval FrontendSimplify FrontendStructs FrontendGlobals FrontendCrep FrontendLoops FrontendWords.
From InitE.InitE Require BaselineCompiler SourceDeclarations SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel Parameters BaselineArtifactLayout SourceOrder SourceSemantics SourceAllocation.
From Galette.cakeml.pancake.proofs Require pan_to_targetProof loop_liveProof crep_arithProof crep_to_loopProof pan_simpProof pan_globalsProof pan_structsProof pan_to_wordProof pan_to_crepProof loop_to_wordProof.
From Galette.cakeml.pancake Require pan_to_word pan_common crepLang loopLang crep_to_loop pan_simp panLang pan_globals pan_to_crep crep_arith loop_to_word.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory HeaderInstallation BitmapSeparation InstallationDomains PanInstallation ArtifactFacts.
From InitE.Guest Require HostMemory Ast.
From InitE.Target Require RegisterNameFacts Configuration.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.HOL.src.string Require string.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts consts_with clock dec_clock code permute_swap stack_swap stack_max.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_call comp_semantics.

Module Qz240.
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
Lemma checked_guest_stack : stack_to_labProof.good_code guest_frame_reg Qz23c.guest_stack.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList StackRemoval.removed) stack_oracle (named_start input ms).
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle StackAllocation.allocated (removed_start input ms).
Proof.
pose proof (stack_to_labProof.initialization_discharge guest_names (backend.data_conf baselineBackendConfig) false (asm.addr_offset ac)
guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location Qz23c.guest_stack stack_oracle
(fromAList StackNames.renamed) stack_oracle guest_saved (guest_lab_start input ms) checked_guest_stack) as D.
assert (saved : EVERY (fun r=>@bool_decide (stack_names.find_name guest_names (r+guest_frame_reg-2) IN guest_saved) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as [<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize (D ltac:(intros;repeat split;reflexivity) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) riscv_names_bijective saved).
unfold Qz23c.guest_stack in D. rewrite RawCalls.rawCalls_eq,StackAllocation.allocated_eq in D.
unfold removed_start,named_start. rewrite <-StackRemoval.removed_eq. exact D.
Qed.
End Qz240.

Module Qz241.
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
Import Qz240.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact (guest_memory_setup input ms R)].
Qed.
End Qz241.

Module Qz242.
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
End Qz242.

Module Qz243.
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
End Qz243.

Module Qz244.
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
End Qz244.

Module Qz245.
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
End Qz245.

Module Qz246.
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
End Qz246.

Module Qz247.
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
End Qz247.

Module Qz248.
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
End Qz248.

Module Qz249.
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
Import Qz244.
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
End Qz249.

Module Qz24a.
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
Import Qz244 Qz245 Qz246 Qz247 Qz248 Qz249.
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
End Qz24a.

Module Qz24b.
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
Import Qz1e Qz20 Qz23.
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

Import Qz226.
Theorem structured_run_for_input input out events n :
input_entry_budget input out n -> sourceBehaviour input=Terminate out events ->
exists c0 res ct, evaluate_decls (set_structs [] (sourceInitialState input)) structured=Some c0 /\
evaluate (entry_call,set_clock (source_overhead+n) c0)=(res,ct) /\
source_outcome res out /\ events=io_events (ffi ct).
Proof.
intros price original. destruct (Qz1e.source_run_of_terminating_cost input out events (source_overhead+n) original price)
as (ctx & s0 & r & t & C & D & E & O & obs). rewrite guest_ast_structs_empty in C; injection C as <-.
destruct (structured_entry input s0 _ _ _ D E ltac:(intros ->; exact O)) as (c0 & ct & decls & run & clk & same).
exists c0,r,ct; repeat split; try assumption; now rewrite same.
Qed.
End Qz24b.

Module Qz24c.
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
End Qz24c.

Module Qz24d.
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
Import Qz24b Qz24c Qz1e Qz20 Qz23.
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
Import Qz226.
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
End Qz24d.

Module Qz24e.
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
Import Qz24b Qz24c Qz1e Qz20 Qz23.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qz24d.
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
Import Qz226.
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
End Qz24e.

Module Qz24f.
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
Import Qz226.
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
End Qz24f.

Module Qz250.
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
Import Qz244 Qz245 Qz246 Qz247 Qz248 Qz249.
Local Open Scope fmap_scope.
Import Qz24a.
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
End Qz250.

Module Qz251.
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
Import Qz24f Qz250.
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
Import Qz226.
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
End Qz251.

Module Qz252.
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
Import Qz226.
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
End Qz252.

Module Qz253.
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
End Qz253.

Module Qz254.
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
Import Qz226.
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
End Qz254.

Module Qz255.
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
End Qz255.

Module Qz256.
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
Import Qz255.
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
End Qz256.

Module Qz257.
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
Import Qz255.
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
End Qz257.

Module Qz258.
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
Import Qz255.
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
End Qz258.

Module Qz259.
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
Import Qz256 Qz257 Qz258.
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
End Qz259.

Module Qz25a.
Import Base.
Import Qz259.

Open Scope N_scope.
Example allocated_segment_rate : program_rate WordPipeline.optimized = Some 308.
Proof. vm_compute. reflexivity. Qed.
End Qz25a.

Module Qz25b.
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
Import Qz255 Qz259 Qz258.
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
End Qz25b.

Module Qz25c.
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
Import Qz255 Qz257.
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
End Qz25c.

Module Qz25d.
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
Import Qz257 Qz259 Qz25c Qz25b Qz255.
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
End Qz25d.

Module Qz25e.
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
Import Qz256 Qz259 Qz258 Qz257 Qz25b Qz25d Qz255.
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
End Qz25e.

Module Qz25f.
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
Import Qz25e Qz259.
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
End Qz25f.
